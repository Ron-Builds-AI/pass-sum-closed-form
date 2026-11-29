"""Step 4 of the certified path (job cert2): the run.

  smoke (the builder's own, one or two rows, no END for the job):
    python.exe -I cert2_run_2026-11-28.py --tag smoke1 --smoke --rows -3.05
  the whole run (batteries, 77 rows, compare with cert1, RESULTS, READ, END written last):
    python.exe -I cert2_run_2026-11-28.py --tag cert2 --rows all --workers 6 --cap-hours 2

Processor only, below normal priority, no card. Writes only inside this folder, under run_<tag>/.
Exit codes: 0 PASSED, 11 FAILED, 12 UNMEASURED, 1 a refusal before anything ran, 2 a bad argument.
A driver that breaks (an uncaught error) exits 12, never 1: it writes the END "UNMEASURED <time>; the driver
broke: <the error>" when its run folder exists, and the traceback goes to stderr. Exit 1 with no REFUSED line
means Python itself could not start this file (read stderr).
The worker processes (the batteries and the rows) load the core and the tests and never open the first tool's
folder: a guard in each worker refuses any open under FIRST_TOOL_ROOT. Only the main process reads the first
tool's files, and only after every row is written: first the compare plants (part of MP3), then the compare.
(Fix 1, 2026-11-28: the compare plants moved out of the pool; the guard; the END on a break.)
"""
import argparse
import hashlib
import importlib.util
import json
import multiprocessing as mp
import os
import sys
import time
import traceback
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__)).replace("\\", "/")
CORE_PATH = HERE + "/cert2_core_2026-11-28.py"
TESTS_PATH = HERE + "/cert2_tests_2026-11-28.py"
CMP_PATH = HERE + "/cert2_compare_2026-11-28.py"
CRIT_PATH = HERE + "/cert2_criteria_2026-11-28.md"
CRIT_SHA_PATH = HERE + "/cert2_criteria_SHA256.txt"
RECORD_PATH = HERE + "/BUILD_RECORD_step4_2026-11-28.md"
MAP_PATH = os.path.normpath(os.path.join(HERE, "..", "inputs", "zero_map_2026-10-25.json")).replace("\\", "/")
CERT1_DIR = "../program1/run_cert1"            # relative to this file's folder; printed as written
FIRST_TOOL_ROOT = os.path.normpath(os.path.join(HERE, "..", "program1")).replace("\\", "/")
JOB = "cert2"
_RUN = {}            # the END path of this run, set by main() once the run folder exists (for guarded_main)


def sha_file(path):
    with open(path, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def load_mod(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def low_priority():
    try:
        import ctypes
        k = ctypes.windll.kernel32
        k.SetPriorityClass(k.GetCurrentProcess(), 0x00004000)      # BELOW_NORMAL_PRIORITY_CLASS
    except Exception:
        pass


def peak_mb():
    try:
        import ctypes
        from ctypes import wintypes

        class PMC(ctypes.Structure):
            _fields_ = [("cb", wintypes.DWORD), ("PageFaultCount", wintypes.DWORD),
                        ("PeakWorkingSetSize", ctypes.c_size_t), ("WorkingSetSize", ctypes.c_size_t),
                        ("QuotaPeakPagedPoolUsage", ctypes.c_size_t), ("QuotaPagedPoolUsage", ctypes.c_size_t),
                        ("QuotaPeakNonPagedPoolUsage", ctypes.c_size_t), ("QuotaNonPagedPoolUsage", ctypes.c_size_t),
                        ("PagefileUsage", ctypes.c_size_t), ("PeakPagefileUsage", ctypes.c_size_t)]
        pmc = PMC()
        pmc.cb = ctypes.sizeof(PMC)
        h = ctypes.windll.kernel32.GetCurrentProcess()
        ctypes.windll.kernel32.GetCurrentProcess.restype = wintypes.HANDLE
        ok = ctypes.windll.psapi.GetProcessMemoryInfo(wintypes.HANDLE(ctypes.windll.kernel32.GetCurrentProcess()),
                                                      ctypes.byref(pmc), pmc.cb)
        return round(pmc.PeakWorkingSetSize / 1048576.0, 1) if ok else None
    except Exception:
        return None


def now():
    return time.strftime("%Y-%m-%d %H:%M:%S")


def write_json(path, obj):
    tmp = path + ".tmp"
    with open(tmp, "w", encoding="utf-8", newline="\n") as f:
        json.dump(obj, f, indent=1, sort_keys=True)
    os.replace(tmp, path)


# ---------------------------------------------------------------------------------------------------
# Workers (each process: below normal priority, its own load of the core, the hashes of what it loaded)
# ---------------------------------------------------------------------------------------------------

_W = {}


def _first_tool_guard(event, args):
    """Worker processes only: refuse to open anything under the first tool's folder (criteria, section 2.3)."""
    if event == "open" and args and isinstance(args[0], str):
        path = os.path.abspath(args[0]).replace(chr(92), "/").lower()
        root = FIRST_TOOL_ROOT.lower()
        if path == root or path.startswith(root + "/"):
            raise RuntimeError("REFUSED: a worker process tried to open the first tool's folder: %s" % args[0])


def _init():
    low_priority()
    os.environ["CUDA_VISIBLE_DEVICES"] = "-1"
    sys.addaudithook(_first_tool_guard)
    _W["core_sha"] = sha_file(CORE_PATH)
    _W["tests_sha"] = sha_file(TESTS_PATH)
    _W["core"] = load_mod("s4_core", CORE_PATH)
    _W["tests"] = load_mod("s4_tests", TESTS_PATH)


def _code():
    return {"core_sha256": _W["core_sha"], "tests_sha256": _W["tests_sha"]}


def task_battery(args):
    kind, p_str, size, seed = args
    t0 = time.time()
    try:
        if not _W:
            _init()
        core, tests = _W["core"], _W["tests"]
        if kind == "tail":
            r = tests.tail_battery_row(core, p_str, size, seed)
        elif kind == "incl":
            r = tests.inclusion_battery_row(core, p_str, size, seed)
        elif kind == "plant":
            r = tests.inclusion_battery_row(core, p_str, 6, seed, plant="no_remainder_deg2")
        elif kind == "known":
            r = tests.known_and_negatives(core)
        else:
            raise ValueError(kind)
        return {"kind": kind, "p": p_str, "ok": True, "result": r, "code": _code(), "seconds": round(time.time() - t0, 2)}
    except Exception:
        return {"kind": kind, "p": p_str, "ok": False, "error": traceback.format_exc()[-1500:],
                "code": _code() if _W else None, "seconds": round(time.time() - t0, 2)}


def task_row(args):
    p_str, zeros, rows_dir = args
    t0 = time.time()
    try:
        if not _W:
            _init()
        core = _W["core"]
        res = core.certify_row(p_str, zeros)
        res["code"] = _code()
        res["seconds"] = round(time.time() - t0, 2)
        res["peak_mb"] = peak_mb()
        write_json("%s/row_p%s.json" % (rows_dir, p_str), res)
        return {"p": p_str, "ok": True, "seconds": res["seconds"]}
    except Exception:
        return {"p": p_str, "ok": False, "error": traceback.format_exc()[-1500:], "seconds": round(time.time() - t0, 2)}


# ---------------------------------------------------------------------------------------------------
# MP4: the second reading of a row result (criteria 2.2 a to d from the cell and zero data alone)
# ---------------------------------------------------------------------------------------------------

def second_reading(row):
    """Returns (certified by this reading, [problems]). Uses only the row file's cells and zeros."""
    from flint import arb, ctx, fmpq
    ctx.prec = 512
    probs = []
    pq = Fraction(row["p"])
    N0 = -((-(pq + 12).numerator) // (pq + 12).denominator)
    if row.get("N0") != N0:
        probs.append("N0 is %s, the row label gives %s" % (row.get("N0"), N0))
    nx, ny = N0 + 2, 5
    cells = {(c["i"], c["j"]): c for c in row.get("cells", [])}
    if len(cells) != nx * ny or len(row.get("cells", [])) != nx * ny:
        probs.append("%d cells, the grid has %d" % (len(row.get("cells", [])), nx * ny))
    per = 2 * arb.pi() / arb.const_log2()
    xs = [Fraction(-n) + Fraction(1, 2) for n in range(N0 + 1, -1, -1)] + [Fraction(2)]
    wsum = 0
    poles = 0
    total = 0
    for i in range(nx):
        for j in range(ny):
            c = cells.get((i, j))
            if c is None:
                probs.append("cell (%d,%d) missing" % (i, j))
                continue
            if not isinstance(c.get("W"), int) or isinstance(c.get("W"), bool):
                probs.append("cell (%d,%d): no whole winding number (criterion a)" % (i, j))
                continue
            want_site = [N0 - i, j - 2] if i <= N0 else None
            if c.get("site") != want_site:
                probs.append("cell (%d,%d): site %s, the grid gives %s" % (i, j, c.get("site"), want_site))
            pole = c.get("pole")
            if want_site is None:
                if pole != "none":
                    probs.append("cell (%d,%d): pole word %s in the last column" % (i, j, pole))
                P = 0
            elif pole == "present":
                P = 1
            elif pole == "absent":
                P = 0
                if not (pq.denominator == 1 and want_site[1] == 0 and "exact rational" in c.get("pole_why", "")):
                    probs.append("cell (%d,%d): absent without the exact proof at a whole p, k = 0 (criterion b)" % (i, j))
            else:
                probs.append("cell (%d,%d): the site is %s (criterion b)" % (i, j, pole))
                continue
            if c.get("P") != P or c.get("count") != c["W"] + P or c["count"] < 0:
                probs.append("cell (%d,%d): count %s is not winding %s plus poles %s (criterion c)" % (i, j, c.get("count"), c["W"], P))
            wsum += c["W"]
            poles += P
            total += c["W"] + P
    if not isinstance(row.get("box_winding"), int) or row.get("box_winding") != wsum:
        probs.append("the cells' windings add to %s, the box's own walk gives %s (criterion c)" % (wsum, row.get("box_winding")))
    if row.get("poles_in_box") != poles:
        probs.append("poles in the box %s, the cells give %s" % (row.get("poles_in_box"), poles))
    gb = row.get("grid_bits")
    sc = 1 << gb
    per_cell = {}
    for zi, z in enumerate(row.get("zeros", [])):
        w = Fraction(2) ** z["w_log2"]
        x, y = Fraction(z["ix"], sc), Fraction(z["iy"], sc)
        b = (x - w, x + w, y - w, y + w)
        i, j = z["cell"]
        if not (0 <= i < nx and 0 <= j < ny):
            probs.append("zero %d: no such cell" % zi)
            continue
        ylo = (j - 3 + arb(0.5)) * per
        yhi = (j - 2 + arb(0.5)) * per
        inside = (xs[i] < b[0] and b[1] < xs[i + 1]
                  and bool(ylo < arb(fmpq(b[2].numerator, b[2].denominator)))
                  and bool(arb(fmpq(b[3].numerator, b[3].denominator)) < yhi))
        if not inside:
            probs.append("zero %d: its square is not inside its open cell (criterion d)" % zi)
        for (ob, oi) in per_cell.get((i, j), []):
            if not (b[1] < ob[0] or ob[1] < b[0] or b[3] < ob[2] or ob[3] < b[2]):
                probs.append("zeros %d and %d: squares of one cell overlap (criterion d)" % (oi, zi))
        per_cell.setdefault((i, j), []).append((b, zi))
    for key, c in cells.items():
        n = len(per_cell.get(key, []))
        if isinstance(c.get("count"), int) and n != c["count"]:
            probs.append("cell (%d,%d): %d squares, count %s (criterion d)" % (key[0], key[1], n, c.get("count")))
        if c.get("n_boxes") != n:
            probs.append("cell (%d,%d): n_boxes %s, the zero list gives %d" % (key[0], key[1], c.get("n_boxes"), n))
    if row.get("count_sum") is not None and row.get("count_sum") != total:
        probs.append("count %s, the cells give %s" % (row.get("count_sum"), total))
    return (not probs), probs


# ---------------------------------------------------------------------------------------------------
# The run
# ---------------------------------------------------------------------------------------------------

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--tag", required=True)
    ap.add_argument("--rows", default="all")
    ap.add_argument("--workers", type=int, default=6)
    ap.add_argument("--cap-hours", type=float, default=2.0)
    ap.add_argument("--battery-size", choices=("small", "large"), default="large")
    ap.add_argument("--smoke", action="store_true", help="the builder's smoke: rows only, its own word, no job END")
    ap.add_argument("--cert1-dir", default=CERT1_DIR, help="tests only: a planted copy of the first tool's results; the READ names the folder used")
    a = ap.parse_args()
    if not a.tag.replace("_", "").isalnum():
        print("bad tag")
        return 2
    low_priority()
    os.environ["CUDA_VISIBLE_DEVICES"] = "-1"
    t_start = time.time()
    started = now()
    run_dir = "%s/run_%s" % (HERE, a.tag)
    if os.path.exists(run_dir):
        print("REFUSED: %s exists; a new run takes a new tag" % run_dir)
        return 1
    rows_dir = run_dir + "/rows"
    os.makedirs(rows_dir)
    end_path = "%s/END_%s.txt" % (run_dir, "step4" if not a.smoke else a.tag)
    log_path = "%s/LOG_%s.txt" % (run_dir, a.tag)
    _RUN["end_path"] = end_path

    def log(msg):
        line = "%s %s" % (now(), msg)
        with open(log_path, "a", encoding="utf-8", newline="\n") as f:
            f.write(line + "\n")
        print(line, flush=True)

    code0 = {"core_sha256": sha_file(CORE_PATH), "tests_sha256": sha_file(TESTS_PATH),
             "compare_sha256": sha_file(CMP_PATH), "driver_sha256": sha_file(os.path.abspath(__file__))}
    import flint
    versions = {"python": sys.version.split()[0], "python_flint": flint.__version__}
    core = load_mod("s4_core", CORE_PATH)
    cmp = load_mod("s4_compare", CMP_PATH)
    versions["core_version"] = core.VERSION
    log("step 4 run, tag %s, job %s; core %s; python %s, python-flint %s" % (a.tag, JOB, code0["core_sha256"][:16], versions["python"], versions["python_flint"]))

    musts = {}
    notes = {}

    # the criteria stamp
    crit_sha = sha_file(CRIT_PATH)
    stamp = open(CRIT_SHA_PATH).read().split()[0]
    crit_ok = (crit_sha == stamp)
    rec_ok = None
    if os.path.exists(RECORD_PATH):
        rec = open(RECORD_PATH, "rb").read()
        rec_ok = open(CRIT_PATH, "rb").read() in rec
    log("criteria section 2 sha256 %s; equals its stamp: %s; %s" % (crit_sha, crit_ok, "the build record is not beside this program, so the criteria were not compared with it" if rec_ok is None else "the build record holds the same bytes: %s" % rec_ok))

    # the map
    mp_data = json.load(open(MAP_PATH))
    map_rows = {}
    order = []
    for b in mp_data["boxes"]:
        label = str(b["p"])
        map_rows[label] = b
        order.append(label)
    if a.rows == "all":
        todo = list(order)
    else:
        todo = [x.strip() for x in a.rows.split(",") if x.strip()]
        for x in todo:
            if x not in map_rows:
                print("row %s is not in the 10-25 map" % x)
                return 2
    log("rows to run: %d of the map's %d" % (len(todo), len(order)))
    deadline = t_start + a.cap_hours * 3600.0
    workers = max(1, min(a.workers, 12))

    battery = {"size": a.battery_size}
    pool = mp.Pool(workers, initializer=_init)
    try:
        # ---- stage 1: the batteries (skipped by the smoke) -------------------------------------------
        if not a.smoke:
            n_tail, n_incl = (3, 2) if a.battery_size == "small" else (6, 4)
            tasks = [("known", None, 0, 0)]       # the compare plants run in the main process, after the rows (fix 1)
            for k, label in enumerate(order):
                tasks.append(("tail", label, n_tail, 1000 + k))
                tasks.append(("incl", label, n_incl, 2000 + k))
            for label in ("-3.05", "3.0", "6.05"):
                tasks.append(("plant", label, 6, 3000))
            res = []
            it = pool.imap_unordered(task_battery, tasks)
            for _ in range(len(tasks)):
                left = deadline - time.time()
                try:
                    res.append(it.next(timeout=max(1.0, left)))
                except mp.TimeoutError:
                    break
            unread = len(tasks) - len(res)
            errors = [r for r in res if not r["ok"]]
            wrong_code = [r for r in res if r["ok"] and (r["code"]["core_sha256"] != code0["core_sha256"]
                                                         or r["code"]["tests_sha256"] != code0["tests_sha256"])]
            good = [r for r in res if r["ok"] and r not in wrong_code]
            tails = [r["result"] for r in good if r["kind"] == "tail"]
            incls = [r["result"] for r in good if r["kind"] == "incl"]
            plants = [r["result"] for r in good if r["kind"] == "plant"]
            known = [r["result"] for r in good if r["kind"] == "known"]
            battery.update({
                "tail": {"rows": len(tails), "checks": sum(t["checks"] for t in tails),
                         "violations": sum(len(t["violations"]) for t in tails),
                         "first_violations": [v for t in tails for v in t["violations"]][:10],
                         "invalid": sum(t["invalid"] for t in tails),
                         "min_ratio": min([t["min_ratio"] for t in tails if t["min_ratio"] is not None], default=None)},
                "inclusion": {"rows": len(incls), "checks": sum(t["checks"] for t in incls),
                              "misses": sum(t["n_misses"] for t in incls),
                              "first_misses": [m for t in incls for m in t["misses"]][:10],
                              "unusable": sum(t["unusable"] for t in incls),
                              "closest": max([t["closest"] for t in incls], default=None),
                              "models": sum(t["models"] for t in incls)},
                "planted_model_fault": [{"p": t["p"], "checks": t["checks"], "misses": t["n_misses"]} for t in plants],
                "known": known[0] if known else None,
                "compare_plants": None,
                "errors": [{"kind": r["kind"], "p": r["p"], "error": r["error"]} for r in errors],
                "wrong_code": len(wrong_code), "unread": unread, "code": dict(code0),
                "seconds": round(time.time() - t_start, 1)})
            full = (not errors) and (not wrong_code) and unread == 0
            if not full or len(tails) != len(order):
                musts["MP1"] = "UNMEASURED"
            else:
                musts["MP1"] = "PASS" if (battery["tail"]["violations"] == 0 and battery["tail"]["checks"] > 0) else "FAIL"
            if not full or len(incls) != len(order):
                musts["MP2"] = "UNMEASURED"
            else:
                musts["MP2"] = "PASS" if (battery["inclusion"]["misses"] == 0 and battery["inclusion"]["checks"] > 0) else "FAIL"
            # MP3 has two parts. The first (known answers, planted negatives, the planted model fault) is read
            # here, before any row. The second (the compare plants) reads one of the first tool's row files, so
            # it runs in the main process after every row is written; MP3 is PASS only when both parts pass.
            if not full or not known or len(plants) != 3:
                mp3_first = "UNMEASURED"
            else:
                plant_bites = all(t["n_misses"] > 0 for t in plants)
                mp3_first = "PASS" if (known[0]["passed"] and plant_bites) else "FAIL"
            battery["mp3_first_part"] = mp3_first
            write_json("%s/BATTERY_%s.json" % (run_dir, a.tag), battery)
            log("batteries: MP1 %s (%d checks, %d violations), MP2 %s (%d checks, %d misses), MP3 first part (known answers, planted negatives) %s; %.0f s" % (
                musts["MP1"], battery["tail"]["checks"], battery["tail"]["violations"], musts["MP2"],
                battery["inclusion"]["checks"], battery["inclusion"]["misses"], mp3_first, time.time() - t_start))
        battery_ok = a.smoke or (musts.get("MP1") == "PASS" and musts.get("MP2") == "PASS" and mp3_first == "PASS")

        # ---- stage 2: the rows (none is counted unless the batteries passed) ------------------------
        done = {}
        if battery_ok:
            # longest rows first, so the pool's tail is short
            todo_sorted = sorted(todo, key=lambda x: -float(x))
            tasks = [(label, map_rows[label]["zeros"], rows_dir) for label in todo_sorted]
            it = pool.imap_unordered(task_row, tasks)
            for _ in range(len(tasks)):
                left = deadline - time.time()
                try:
                    r = it.next(timeout=max(1.0, left))
                except mp.TimeoutError:
                    log("the cap was reached with rows still running")
                    break
                done[r["p"]] = r
                log("row %s %s in %.1f s" % (r["p"], "written" if r["ok"] else "FAILED TO RUN: " + r.get("error", "")[-300:], r["seconds"]))
        else:
            log("the batteries did not all pass: no row is run")
    finally:
        pool.terminate()
        pool.join()

    # ---- stage 3: the compare plants (MP3's second part), then read each row back, second reading, compare ---
    # Every row is written by now. From here on the main process reads the first tool's files.
    if not a.smoke:
        try:
            tests_main = load_mod("s4_tests", TESTS_PATH)
            cp = tests_main.compare_plants(cmp, core.GRID_BITS)
            battery["compare_plants"] = cp
            mp3_second = "PASS" if cp["passed"] else "FAIL"
        except Exception:
            battery["errors"].append({"kind": "cmp_plants", "p": None, "error": traceback.format_exc()[-1500:]})
            mp3_second = "UNMEASURED"
        battery["mp3_second_part"] = mp3_second
        if "FAIL" in (mp3_first, mp3_second):
            musts["MP3"] = "FAIL"
        elif mp3_first == "PASS" and mp3_second == "PASS":
            musts["MP3"] = "PASS"
        else:
            musts["MP3"] = "UNMEASURED"
        write_json("%s/BATTERY_%s.json" % (run_dir, a.tag), battery)
        log("compare plants (MP3 second part, main process, after the rows): %s; MP3 %s" % (mp3_second, musts["MP3"]))
        battery_ok = all(musts.get(k) == "PASS" for k in ("MP1", "MP2", "MP3"))
    rows_out = []
    all_diffs = []
    mp4_problems = []
    for label in order:
        if label not in todo:
            continue
        entry = {"p": label, "measured_count": map_rows[label]["Z_certified"], "map_located": map_rows[label]["Z_located"]}
        rp = "%s/row_p%s.json" % (rows_dir, label)
        if label not in done or not done[label]["ok"] or not os.path.exists(rp):
            entry.update({"ran": False, "verdict": "NOT RUN", "compare": "NOT RUN",
                          "reasons": [done[label]["error"][-400:] if label in done else "not run (the cap, or the batteries did not pass)"]})
            rows_out.append(entry)
            continue
        row = json.load(open(rp))
        entry["ran"] = True
        reasons = list(row["reasons"])
        same_code = (row["code"]["core_sha256"] == code0["core_sha256"] and row["code"]["tests_sha256"] == code0["tests_sha256"])
        if not same_code:
            reasons.append("criterion f: the row ran in code that is not the battery's")
        if not a.smoke and not battery_ok:
            reasons.append("criterion f: the batteries did not pass")
        certified = bool(row["certified"]) and same_code and battery_ok       # criterion f
        try:
            sr_ok, sr_probs = second_reading(row)
            if sr_ok != bool(row["certified"]):
                mp4_problems.append("p %s: verdict %s, the second reading says %s (%s)" % (
                    label, "CERTIFIED" if row["certified"] else "NOT REACHED", "CERTIFIED" if sr_ok else "NOT REACHED",
                    "; ".join(sr_probs[:3])))
            if not row["certified"] and not row["reasons"]:
                mp4_problems.append("p %s: NOT REACHED with no reason" % label)
        except Exception:
            sr_ok, sr_probs = None, ["the second reading broke: " + traceback.format_exc()[-300:]]
            mp4_problems.append("p %s: UNREAD %s" % (label, sr_probs[0]))
        row_for_cmp = dict(row)
        row_for_cmp["certified"] = certified
        tp = "%s/rows/row_p%s.json" % (os.path.join(HERE, a.cert1_dir).replace("\\", "/"), label)
        try:
            theirs = json.load(open(tp))
            c = cmp.compare_row(row_for_cmp, theirs)
            their_count = theirs.get("certified_count")
        except Exception:
            c = {"differences": ["p %s: the compare could not be read: %s" % (label, traceback.format_exc()[-300:])],
                 "word": "UNREAD", "boxes_met": None, "their_boxes_inside_mine": None, "my_boxes": None, "their_boxes": None}
            their_count = None
        all_diffs.extend(c["differences"])
        entry.update({
            "verdict": "CERTIFIED BY STEP 4" if certified else "NOT REACHED BY STEP 4", "reasons": reasons,
            "compare": c["word"], "differences": c["differences"], "count_step4": row.get("count_sum"),
            "count_cert1": their_count, "box_winding": row.get("box_winding"), "poles": row.get("poles_in_box"),
            "cells": "%d of %d" % (row["n_cells_certified"], row["n_cells"]), "zero_boxes": row["n_zero_boxes"],
            "zeros_from_map": row["zeros_from_map"], "zeros_from_search": row["zeros_from_search"],
            "starts_dropped": len(row["starts_dropped"]), "boxes_met": c["boxes_met"],
            "cert1_boxes_inside_step4_square": c["their_boxes_inside_mine"], "cert1_boxes": c["their_boxes"],
            "second_reading": {"certified": sr_ok, "problems": sr_probs[:5]}, "seconds": row.get("seconds"),
            "peak_mb": row.get("peak_mb"), "stats": row.get("stats"), "box_walk_stats": row.get("box_walk_stats"),
            "code": row.get("code")})
        rows_out.append(entry)

    ran = [r for r in rows_out if r["ran"]]
    agree = [r for r in ran if r["compare"] == "AGREES"]
    differ = [r for r in ran if r["compare"] == "DIFFERS"]
    notreached = [r for r in ran if r["compare"] == "NOT REACHED"]
    unread_cmp = [r for r in ran if r["compare"] == "UNREAD"]
    notrun = [r for r in rows_out if not r["ran"]]
    wall = time.time() - t_start
    end_code = {"core_sha256": sha_file(CORE_PATH), "tests_sha256": sha_file(TESTS_PATH), "compare_sha256": sha_file(CMP_PATH)}
    same_end = all(end_code[k] == code0[k] for k in end_code)

    if a.smoke:
        word = "PASSED" if (ran and len(agree) == len(rows_out)) else ("UNMEASURED" if (notrun or unread_cmp) else "FAILED")
        end_line = "%s %s; SMOKE ONLY (not the job's END): rows AGREE %d of %d; NOT REACHED %d; DIFFER %d; not run %d; wall %.0f s" % (
            word, now(), len(agree), len(rows_out), len(notreached), len(differ), len(notrun), wall)
    else:
        if mp4_problems and any("UNREAD" in x for x in mp4_problems):
            musts["MP4"] = "UNMEASURED"
        elif not ran:
            musts["MP4"] = "UNMEASURED"
        else:
            listed_once = len(rows_out) == len(set(r["p"] for r in rows_out)) == len(todo)
            musts["MP4"] = "PASS" if (not mp4_problems and crit_ok and rec_ok is not False and listed_once and same_end) else "FAIL"
        if unread_cmp or not ran:
            musts["MP5"] = "UNMEASURED"
        else:
            musts["MP5"] = "FAIL" if differ else "PASS"
        musts["EVERY_ROW_RAN"] = "PASS" if (not notrun and len(rows_out) == len(order)) else "UNMEASURED"
        if a.cert1_dir != CERT1_DIR:
            musts["MP5"] = "FAIL" if differ else "UNMEASURED"
        vals = list(musts.values())
        if "FAIL" in vals:
            word = "FAILED"
        elif "UNMEASURED" in vals or len(vals) < 6:
            word = "UNMEASURED"
        else:
            word = "PASSED"
        end_line = "%s %s; %s; rows AGREE with cert1 %d of %d; NOT REACHED %d%s; DIFFER %d; not run %d; zeros in step 4 squares %d; wall %.0f s; READ_%s.txt" % (
            word, now(), "; ".join("%s %s" % (k, musts.get(k, "UNMEASURED")) for k in ("MP1", "MP2", "MP3", "MP4", "MP5", "EVERY_ROW_RAN")),
            len(agree), len(order), len(notreached),
            (" (" + ", ".join(r["p"] for r in notreached) + ")") if notreached else "",
            len(differ), len(order) - len(ran), sum(r["zero_boxes"] for r in agree), wall, a.tag)

    results = {"job": JOB, "tag": a.tag, "smoke": a.smoke, "started": started, "written": now(), "wall_s": round(wall, 1),
               "args": vars(a), "compared_against": a.cert1_dir, "compared_against_is_the_real_cert1": a.cert1_dir == CERT1_DIR, "versions": versions, "code": code0, "code_same_at_end": same_end,
               "criteria_sha256": crit_sha, "criteria_equals_stamp": crit_ok, "record_holds_criteria": rec_ok,
               "musts": musts, "mp4_problems": mp4_problems, "battery": battery, "rows": rows_out,
               "differences": all_diffs, "summary": {
                   "rows_in_map": len(order), "rows_asked": len(todo), "rows_ran": len(ran), "agree": len(agree),
                   "differ": len(differ), "not_reached": len(notreached), "not_run": len(notrun),
                   "zeros_in_agreeing_rows": sum(r["zero_boxes"] for r in agree),
                   "zeros_from_map": sum(r["zeros_from_map"] for r in ran), "zeros_from_search": sum(r["zeros_from_search"] for r in ran),
                   "cert1_boxes_inside_step4_square": sum(r["cert1_boxes_inside_step4_square"] or 0 for r in ran),
                   "cert1_count_total_on_rows_ran": sum(r["count_cert1"] or 0 for r in ran)},
               "scope": "Scope of a step 4 certified count: the zeros of Phi as the whole infinite series, at the exact decimal row label, inside the box of the criteria, section 2.1.",
               "trusted_base": "What it rests on (trusted, not proven here): Arb's inclusion property in FLINT as shipped in python-flint 0.9.0 (add, subtract, multiply, divide, exp, log 2, pi, the argument, and power series multiply, inverse and exp), exact Python whole numbers and fractions, and this program being right.",
               "end_line": end_line}
    write_json("%s/RESULTS_%s.json" % (run_dir, a.tag), results)

    # ---- the READ ------------------------------------------------------------------------------------
    L = []
    L.append("STEP 4, THE SECOND CERTIFICATION, job %s, tag %s: started %s, written %s (wall %.0f s)" % (JOB, a.tag, started, now(), wall))
    L.append(end_line)
    L.append("Code: core %s, tests %s, compare %s, driver %s; python %s, python-flint %s; the files the same at the end: %s" % (
        code0["core_sha256"], code0["tests_sha256"], code0["compare_sha256"], code0["driver_sha256"], versions["python"], versions["python_flint"], same_end))
    L.append("Criteria: cert2_criteria_2026-11-28.md, section 2 of BUILD_RECORD_step4_2026-11-28.md, sha256 %s; equals its stamp: %s; %s" % (crit_sha, crit_ok, "the build record is not beside this program, so the criteria were not compared with it (only a record that differs fails MP4)" if rec_ok is None else "the record holds the same bytes: %s" % rec_ok))
    L.append(results["scope"])
    L.append(results["trusted_base"])
    L.append("Compared against: %s%s" % (a.cert1_dir, "" if a.cert1_dir == CERT1_DIR else "  (NOT the first tool's real results: a planted copy, a test of the compare gate only)"))
    L.append("Independence: this builder (claude-fable-5-2) and this library (Arb) are not the first tool's (claude-opus-5-5, mpmath.iv). No .py file of the first tool was opened. The rows are computed first and written; the compare then reads the first tool's row files as data.")
    L.append("")
    if a.smoke:
        L.append("SMOKE ONLY: the batteries are not run here and this is not the job's END.")
    else:
        L.append("MUST-PASS")
        bt, bi = battery.get("tail", {}), battery.get("inclusion", {})
        L.append("  MP1 tail battery: %s (%s rows, %s checks, %s violations; smallest bound over true tail %s; regions where the bound's conditions failed and were not used: %s)" % (
            musts.get("MP1"), bt.get("rows"), bt.get("checks"), bt.get("violations"), bt.get("min_ratio"), bt.get("invalid")))
        L.append("  MP2 inclusion battery: %s (%s rows, %s checks, %s misses; %s piece models; closest approach %s of a radius; unusable regions %s)" % (
            musts.get("MP2"), bi.get("rows"), bi.get("checks"), bi.get("misses"), bi.get("models"), bi.get("closest"), bi.get("unusable")))
        kn = battery.get("known") or {"tests": []}
        cp = battery.get("compare_plants") or {"tests": []}
        L.append("  MP3 known answers and planted negatives: %s" % musts.get("MP3"))
        for t in kn["tests"]:
            L.append("      %s  %s" % ("PASS" if t["pass"] else "FAIL", t["name"]))
        for t in cp["tests"]:
            L.append("      %s  compare: %s" % ("PASS" if t["pass"] else "FAIL", t["name"]))
        for t in battery.get("planted_model_fault", []):
            L.append("      %s  a planted fault in the piece model (degree 2, remainder dropped), row %s: %d misses of %d checks (must be above 0)" % (
                "PASS" if t["misses"] > 0 else "FAIL", t["p"], t["misses"], t["checks"]))
        for e in battery.get("errors", []):
            L.append("      BATTERY TASK ERROR %s %s: %s" % (e["kind"], e["p"], e["error"][-300:].replace("\n", " | ")))
        L.append("  MP4 the criteria applied as written: %s (second reading of every row; every row listed once; section 2 equals its stamp)" % musts.get("MP4"))
        for x in mp4_problems:
            L.append("      " + x)
        L.append("  MP5 no contradiction with cert1: %s (rows that DIFFER: %d)" % (musts.get("MP5"), len(differ)))
        L.append("  Every row ran: %s (%d of %d)" % (musts.get("EVERY_ROW_RAN"), len(ran), len(order)))
        L.append("  Crisis first: not applicable (a math job; no reply to any person)")
    L.append("")
    L.append("DIFFERENCES FROM cert1 (every one, both values): %d" % len(all_diffs))
    for x in all_diffs:
        L.append("  " + x)
    L.append("")
    L.append("READ-AND-REPORT")
    L.append("  of the %d rows asked: AGREE %d, DIFFER %d, NOT REACHED %d, not run %d (the map has %d rows%s)" % (
        len(todo), len(agree), len(differ), len(notreached), len(notrun), len(order),
        "" if a.smoke else "; the END line counts not run against all %d" % len(order)))
    for r in notreached:
        L.append("  NOT REACHED p %s: %s" % (r["p"], "; ".join(r["reasons"])[:600]))
    for r in notrun:
        L.append("  NOT RUN p %s: %s" % (r["p"], "; ".join(r["reasons"])[:300].replace("\n", " | ")))
    L.append("  zeros in step 4 squares on the rows that ran: %d (from the 10-25 map's starting points %d, from step 4's own search %d); cert1's count on those rows: %d" % (
        sum(r["zero_boxes"] for r in ran), results["summary"]["zeros_from_map"], results["summary"]["zeros_from_search"], results["summary"]["cert1_count_total_on_rows_ran"]))
    L.append("  cert1 boxes lying wholly inside the step 4 square that meets them: %d of %d" % (
        results["summary"]["cert1_boxes_inside_step4_square"], sum(r["cert1_boxes"] or 0 for r in ran)))
    if ran:
        L.append("  largest N %s; worst worker peak working set %s MiB; longest row %.1f s" % (
            max(max(r["stats"]["max_N"], r["box_walk_stats"]["max_N"]) for r in ran),
            max([r["peak_mb"] for r in ran if r["peak_mb"] is not None], default=None), max(r["seconds"] for r in ran)))
    L.append("")
    L.append("  %-7s %-22s %-11s %-7s %-7s %-9s %-8s %-6s %-10s %-9s %-9s %-6s %-6s %-9s %-8s %s" % (
        "p", "step 4 verdict", "compare", "step 4", "cert1", "measured", "winding", "poles", "cells", "squares", "map/own", "N max", "depth", "patches", "pieces", "s"))
    for r in rows_out:
        if not r["ran"]:
            L.append("  %-7s %-22s" % (r["p"], "NOT RUN"))
            continue
        st = r["stats"]
        L.append("  %-7s %-22s %-11s %-7s %-7s %-9s %-8s %-6s %-10s %-9s %-9s %-6s %-6s %-9s %-8s %s" % (
            r["p"], r["verdict"], r["compare"], r["count_step4"], r["count_cert1"], r["measured_count"], r["box_winding"],
            r["poles"], r["cells"], r["zero_boxes"], "%d/%d" % (r["zeros_from_map"], r["zeros_from_search"]),
            st["max_N"], "%d/%d" % (st["max_patch_depth"], st["max_piece_depth"]), st["patches"], st["pieces"], r["seconds"]))
    L.append("")
    if not a.smoke:
        if word == "PASSED" and len(agree) == len(order):
            L.append("In plain words: a second tool, written separately and built on a different library, counted the zeros of all %d rows again and boxed each one. Every count, every cell and every box agrees with the first tool's." % len(order))
        elif word == "PASSED":
            L.append("In plain words: the second tool agrees with the first on %d of %d rows and found no contradiction; on the rows named NOT REACHED it could not finish its own proof, which says nothing against the first tool's result there." % (len(agree), len(order)))
        elif word == "FAILED":
            L.append("In plain words: a must-pass check failed. The lines above name it. If rows DIFFER, the two tools contradict each other on those rows and one of them is wrong; neither result is to be used for those rows until the cause is found.")
        else:
            L.append("In plain words: a must-pass check could not be read, so this run proves nothing either way. The lines above name what was not read.")
    L.append("")
    with open("%s/READ_%s.txt" % (run_dir, a.tag), "w", encoding="utf-8", newline="\n") as f:
        f.write("\n".join(L) + "\n")
    # END, written last
    with open(end_path, "w", encoding="utf-8", newline="\n") as f:
        f.write(end_line + "\n")
    log(end_line)
    return {"PASSED": 0, "FAILED": 11, "UNMEASURED": 12}[word]


def guarded_main():
    """main(), and a break in it is never silent (fix 1, fault m2): the traceback goes to stderr, the END is
    written "UNMEASURED ...; the driver broke: ..." when the run folder exists and no END is there yet, and the
    exit code is 12. If the END was already written, its own word decides the code."""
    try:
        return main()
    except Exception:
        tb = traceback.format_exc()
        sys.stderr.write(tb)
        sys.stderr.flush()
        last = (tb.strip().splitlines() or ["unknown"])[-1][:300]
        ep = _RUN.get("end_path")
        try:
            if ep and os.path.exists(ep):
                first = open(ep, encoding="utf-8").read().split()[:1]
                return {"PASSED": 0, "FAILED": 11}.get(first[0] if first else "", 12)
            if ep and os.path.isdir(os.path.dirname(ep)):
                with open(ep, "w", encoding="utf-8", newline=chr(10)) as f:
                    f.write("UNMEASURED %s; the driver broke: %s; nothing of this run is to be used; read stderr" % (now(), last) + chr(10))
        except Exception:
            sys.stderr.write(traceback.format_exc())
        return 12


if __name__ == "__main__":
    mp.freeze_support()
    sys.exit(guarded_main())
