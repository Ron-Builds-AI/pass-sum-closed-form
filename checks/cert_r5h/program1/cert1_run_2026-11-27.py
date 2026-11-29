# cert1_run_2026-11-27.py (program cert1, 2026-11-27; FIX 1 the same evening): the detached run of the certified zero count, and the smoke.
#
# Smoke (one process):  python -B cert1_run_2026-11-27.py --tag smoke1 --smoke-only
#   certifies the smallest row (p = -3.05) in this process and writes run_<tag>/SMOKE_ROW_<tag>.json (deterministic: exact integers and
#   strings only, no clock, and the sha256 of the core and tests this process ran) and its timing beside it. Nothing else. This is the
#   builder's smoke, not the job's run: its END word is the smoke's own verdict (FIX 1, T6): PASSED when the smoke row is CERTIFIED,
#   FAILED when it is NOT CERTIFIED, UNMEASURED when its task failed.
# Full run (started detached by a launcher):  python -B cert1_run_2026-11-27.py --tag cert1 --workers 6 --cap-hours 2
#   stage 1, MP1 to MP3: the large battery (tail and inclusion on every row, the known answers, the negatives), spread over the workers;
#   stage 2, MP4: the smoke row computed here, its file compared byte for byte with SMOKE_ROW_ref.json (the smoke's row, staged beside this file);
#   stage 3: every row, largest first, only when MP1 to MP4 all passed; each row's verdict by the criteria of BUILD_RECORD section 2.2;
#   MP5: the criteria applied a second time, from each row file's cell and zero data alone, and compared with the verdict (FIX 1, m4);
#   last: READ_<tag>.txt, RESULTS_<tag>.json, CERTIFIED_ROWS_<tag>.txt, then END_<tag>.txt.
# END_<tag>.txt, first word PASSED, FAILED or UNMEASURED (BUILD_RECORD section 2.3). A run the cap cut short in stage 3 keeps the word its
# must-pass checks earn and says so next: "PASSED <date>; CUT SHORT BY THE CAP: <n> of <m> rows not run; ..." (FIX 1, T2).
# Exit codes (FIX 1, T3; the launcher's CHAIN_EXIT_<tag>.txt records them): 0 PASSED with every row run, 10 PASSED but CUT SHORT BY THE
# CAP, 11 FAILED, 12 UNMEASURED, 1 a refusal before the run or a crash before END was written, 2 a bad argument. CHAIN_EXIT without END
# means the run died; the END file is the record, the code is its echo.
# Side effects: files in run_<tag>/ only; up to --workers processes on the processor (CUDA_VISIBLE_DEVICES=-1 is set by the launcher);
# nothing leaves the machine. A NOT CERTIFIED row never fails the job; only the must-pass checks do (BUILD_RECORD section 2.3).
import argparse, ctypes, hashlib, json, multiprocessing, os, sys, time, traceback, types
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
CORE = os.path.join(HERE, "cert1_core_2026-11-27.py")
TESTS = os.path.join(HERE, "cert1_tests_2026-11-27.py")
INPUTS = os.path.normpath(os.path.join(HERE, "..", "inputs"))
SELF = os.path.abspath(__file__)
SMOKE_P = "-3.05"
EXPECT_SMOKE = os.path.join(HERE, "SMOKE_ROW_ref.json")
EXIT_CODE = {"PASSED": 0, "PASSED_CUT": 10, "FAILED": 11, "UNMEASURED": 12}
SCOPE = ("Scope of every certified count: the zeros of Phi as the infinite series (every term; the terms past N bounded rigorously, "
         "section 3), at the exact decimal row label p (5.05 means 505/100), inside the paper's box. The measured counts were computed "
         "with the sum to n = 200 (the 10-25 map) or n = 280 (the 30-digit rerun) at the nearest double to p, which is about 2e-16 from "
         "the decimal on the 40 rows ending in .01, .05, .95 or .99 and equal to it on the other 37.")
BASE = ("What the proof rests on (trusted, not proven here): exact Python integers; mpmath 1.3.0 at 320 bits returning exp, log 2 and pi "
        "within relative 2^-300, and cos and sin within absolute 2^-300, of the true values (each is widened by 2^-298 before use; "
        "mpmath's interval exp is not always rounded outward, so its direction is not relied on; the worst exp error measured was "
        "relative 2^-331); mpmath's interval add, subtract, multiply and divide rounding outward (each computes the exact result, or keeps "
        "a sticky bit, then rounds in the stated direction; read in its source); and this program being right, which two checkers read "
        "and the batteries test. No second library has re-checked these rows yet (step 4).")


def _load_from_bytes(name, path):
    """FIX 1 (m5): read the file once, hash exactly those bytes and run exactly those bytes as the module, so the hash names the code
    this process runs (each worker does the same when it starts, and names its hashes in every result it returns)"""
    with open(path, "rb") as f:
        src = f.read()
    m = types.ModuleType(name)
    m.__file__ = path
    m.LOADED_SHA256 = hashlib.sha256(src).hexdigest()
    sys.modules[name] = m
    exec(compile(src, path, "exec"), m.__dict__)
    return m


cc = _load_from_bytes("cert_core", CORE)
ct = _load_from_bytes("cert_tests", TESTS)      # cert_tests takes sys.modules["cert_core"]: one core per process
if ct.cc is not cc:
    raise RuntimeError("cert_tests did not take the driver's copy of the core")
CORE_SHA, TESTS_SHA = cc.LOADED_SHA256, ct.LOADED_SHA256


class _PMC(ctypes.Structure):
    _fields_ = [("cb", ctypes.c_ulong), ("PageFaultCount", ctypes.c_ulong), ("PeakWorkingSetSize", ctypes.c_size_t),
                ("WorkingSetSize", ctypes.c_size_t), ("QuotaPeakPagedPoolUsage", ctypes.c_size_t), ("QuotaPagedPoolUsage", ctypes.c_size_t),
                ("QuotaPeakNonPagedPoolUsage", ctypes.c_size_t), ("QuotaNonPagedPoolUsage", ctypes.c_size_t),
                ("PagefileUsage", ctypes.c_size_t), ("PeakPagefileUsage", ctypes.c_size_t)]


def peak_mem_mb():
    """this process's peak working set so far, MiB (Windows); None where it cannot be read"""
    try:
        k32, psapi = ctypes.windll.kernel32, ctypes.windll.psapi
        k32.GetCurrentProcess.restype = ctypes.c_void_p
        psapi.GetProcessMemoryInfo.argtypes = [ctypes.c_void_p, ctypes.POINTER(_PMC), ctypes.c_ulong]
        pmc = _PMC()
        pmc.cb = ctypes.sizeof(_PMC)
        if psapi.GetProcessMemoryInfo(k32.GetCurrentProcess(), ctypes.byref(pmc), pmc.cb):
            return round(pmc.PeakWorkingSetSize / 2 ** 20, 1)
    except Exception:
        pass
    return None


def now():
    return time.strftime("%Y-%m-%d %H:%M:%S")


def load_rows():
    """the 77 rows: p key (repr of the 10-25 double), the located zeros as exact fractions, the measured counts"""
    d = json.load(open(os.path.join(INPUTS, "zero_map_2026-10-25.json"), encoding="utf-8"))
    found = {}
    import csv
    for r in csv.DictReader(open(os.path.join(INPUTS, "zeros_found_2026-11-27.csv"), encoding="utf-8")):
        found.setdefault(repr(float(r["p"])), []).append((str(Fraction(r["re"])), str(Fraction(r["im"]))))
    rows = []
    for b in d["boxes"]:
        pk = repr(b["p"])
        zs = [(str(Fraction(z[0])), str(Fraction(z[1]))) for z in b["zeros"]] + found.get(pk, [])
        rows.append(dict(p=pk, N0=b["N0"], zeros=zs, measured_count=b["Z_certified"], located_10_25=b["Z_located"], match_10_25=b["match"],
                         poles_10_25=b["poles_in"], winding_10_25=b["W"], found_rerun=len(found.get(pk, []))))
    return rows


def row_file_dict(out):
    """a row's file: the core's result and the sha256 of the core and tests that computed it (FIX 1, m5). Deterministic."""
    return dict(out["result"], code=dict(core_sha256=out["core_sha256"], tests_sha256=out["tests_sha256"]))


def row_bytes(d):
    return json.dumps(d, sort_keys=True, separators=(",", ":")).encode("utf-8")


# ----------------------------------------------------------------------------------------------------------- the worker
def task(t):
    t0 = time.time()
    out = dict(name=t["name"], kind=t["kind"], p=t.get("p"), core_sha256=CORE_SHA, tests_sha256=TESTS_SHA)
    try:
        quiet = lambda m: None
        if t["kind"] == "row":
            fn = cc.PhiFn(Fraction(t["p"]))
            res, tim = cc.certify_row(fn, [(Fraction(a), Fraction(b)) for a, b in t["zeros"]])
            out.update(result=res, timing=tim, N0_matches=(fn.N0 == t["N0"]))
        elif t["kind"] == "tail":
            out.update(result=ct.tail_battery([t["p"]], t["n"], log=quiet))
        elif t["kind"] == "incl":
            out.update(result=ct.inclusion_battery([t["p"]], t["n_pts"], t["n_balls"], t["n_models"], log=quiet, nnear=t["n_near"],
                                                   nbound=t["n_bound"]))
        elif t["kind"] == "known":
            out.update(result=ct.known_answers(log=quiet))
        elif t["kind"] == "neg":
            out.update(result=ct.negatives(log=quiet))
        out["ok"] = True
    except Exception:
        out["ok"] = False
        out["error"] = traceback.format_exc()[-1500:]
    out["wall"] = round(time.time() - t0, 2)
    out["peak_mb"] = peak_mem_mb()
    out["pid"] = os.getpid()
    return out


def run_pool(tasks, workers, log, deadline):
    """runs the tasks, returns (results by name, stopped_by_cap)"""
    res = {}
    if workers <= 1:
        for t in tasks:
            if time.time() > deadline:
                return res, True
            r = task(t)
            res[r["name"]] = r
            log("done %s ok %s %.1f s peak %s MiB" % (r["name"], r["ok"], r["wall"], r["peak_mb"]))
        return res, False
    ctx = multiprocessing.get_context("spawn")
    pool = ctx.Pool(workers)
    stopped = False
    try:
        it = pool.imap_unordered(task, tasks)
        while True:
            left = deadline - time.time()
            if left <= 0:
                stopped = True
                break
            try:
                r = it.next(timeout=min(left, 60))
            except multiprocessing.TimeoutError:
                continue
            except StopIteration:
                break
            res[r["name"]] = r
            log("done %s ok %s %.1f s peak %s MiB (%d of %d)" % (r["name"], r["ok"], r["wall"], r["peak_mb"], len(res), len(tasks)))
    finally:
        if stopped:
            pool.terminate()
        else:
            pool.close()
        pool.join()
    return res, stopped


# ----------------------------------------------------------------------------------------------------------- MP5: the second reading
def recheck_row(p, res, n_listed, n0_10_25):
    """FIX 1 (m4, T2): criteria 1 to 4 of BUILD_RECORD section 2.2 applied a second time, from the row file's cell and zero data alone,
    never from its own 'certified' and 'reasons' fields; the box N0 against the 10-25 box. Criterion 5 (the tail in every enclosure) is
    how the core is built and is not visible in a row file; criterion 6 (the code and the battery) is the driver's, read beside this.
    The facts in the file (a winding, a proven box) are taken as the core wrote them; what is re-read is whether they meet the criteria.
    Returns (meets criteria 1 to 4, problems)."""
    probs = []
    fn = cc.PhiFn(Fraction(p))
    X, Y = cc.row_geometry(fn)
    nx, ny = len(X) - 1, len(Y) - 1
    N0 = fn.N0
    if N0 != n0_10_25:
        probs.append("the box differs from the 10-25 box (N0 %d, the map %d)" % (N0, n0_10_25))
    cells = res.get("cells") or []
    if sorted((c["i"], c["j"]) for c in cells) != [(i, j) for i in range(nx) for j in range(ny)]:
        return False, probs + ["the file does not hold the row's %d cells once each" % (nx * ny)]
    whole = fn.p_int is not None
    sumP = 0
    allP = True
    for c in cells:
        i, j = c["i"], c["j"]
        tag = "cell (%d,%d)" % (i, j)
        W = c["W"]
        if not isinstance(W, int) or isinstance(W, bool):
            probs.append(tag + ": no certified winding (criterion 1)")
            W = None
        P = None
        if i <= N0:
            n_s, k_s = N0 - i, j - 2
            if c["site"] != [n_s, k_s]:
                probs.append(tag + ": site %s, the box's site is [%d, %d] (criterion 2)" % (c["site"], n_s, k_s))
            elif c["pole"] == "present":
                P = 1
            elif c["pole"] == "absent" and whole and k_s == 0 and c["pole_why"] == "exact integer Q_n = 0":
                P = 0
            else:
                probs.append(tag + ": the site is %s (%s), not decided as the criterion allows (criterion 2)" % (c["pole"], c["pole_why"]))
        elif c["site"] is None and c["pole"] == "none":
            P = 0
        else:
            probs.append(tag + ": a site in the last column (criterion 2)")
        if P is None:
            allP = False
        else:
            sumP += P
        if W is not None and P is not None and (c["count"] != W + P or c["P"] != P):
            probs.append(tag + ": count %s, but W + P = %d (criterion 3)" % (c["count"], W + P))
    counts = [c["count"] for c in cells]
    if allP and all(isinstance(x, int) and not isinstance(x, bool) for x in counts):
        bw = res.get("box_winding")
        if not isinstance(bw, int) or isinstance(bw, bool):
            probs.append("the box's own walk has no certified winding (criterion 3)")
        elif sum(counts) != bw + sumP or res.get("poles_in_box") != sumP:
            probs.append("the cells sum to %d, the box's winding %d plus its poles %d do not (criterion 3)" % (sum(counts), bw, sumP))
    zeros = res.get("zeros") or []
    if len(zeros) != n_listed or sorted(z.get("index") for z in zeros) != list(range(n_listed)):
        probs.append("the file holds %d zeros, the located list %d (criterion 4)" % (len(zeros), n_listed))
    per_cell = {}
    for z in zeros:
        if not z.get("proven") or z.get("u_box_units") is None or z.get("cell") is None:
            probs.append("zero %s has no proven box (criterion 4)" % z.get("index"))
            continue
        ci, cj = z["cell"]
        x0, x1, y0, y1 = (int(t) for t in z["u_box_units"])
        if not (0 <= ci < nx and 0 <= cj < ny) or not (x1 - x0 == y1 - y0 > 0):
            probs.append("zero %s: not a square box in a cell of the row (criterion 4)" % z["index"])
            continue
        if not (X[ci] < x0 and x1 < X[ci + 1] and Y[cj][0] + Y[cj][2] < y0 and y1 < Y[cj + 1][0] - Y[cj + 1][2]):
            probs.append("zero %s: its box is not inside its open cell (criterion 4)" % z["index"])
        per_cell.setdefault((ci, cj), []).append((x0, x1, y0, y1))
    for key, bx in sorted(per_cell.items()):
        for a in range(len(bx)):
            for b in range(a + 1, len(bx)):
                A, B = bx[a], bx[b]
                if not (A[1] < B[0] or B[1] < A[0] or A[3] < B[2] or B[3] < A[2]):
                    probs.append("cell (%d,%d): two proven boxes overlap (criterion 4)" % key)
    for c in cells:
        nb = len(per_cell.get((c["i"], c["j"]), []))
        if isinstance(c["count"], int) and nb != c["count"]:
            probs.append("cell (%d,%d): %d proven boxes, count %d (criterion 4)" % (c["i"], c["j"], nb, c["count"]))
    return (not probs), probs


# ----------------------------------------------------------------------------------------------------------- main
def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--tag", required=True)
    ap.add_argument("--workers", type=int, default=6)
    ap.add_argument("--cap-hours", type=float, default=4.0)
    ap.add_argument("--smoke-only", action="store_true")
    ap.add_argument("--battery-size", default="large", choices=["small", "large"])
    ap.add_argument("--rows", default="all", help="all, or a comma list of p (test tags only)")
    a = ap.parse_args()
    if not a.tag.replace("_", "").replace("-", "").isalnum():
        sys.exit("REFUSED: the tag may hold letters, digits, - and _ only")
    if a.workers > 6 or a.workers < 1:
        sys.exit("REFUSED: 1 to 6 workers")
    if a.rows != "all" and not a.tag.startswith("test"):
        sys.exit("REFUSED: --rows is for test tags only")
    run_dir = os.path.join(HERE, "run_%s" % a.tag)
    end_path = os.path.join(run_dir, "END_%s.txt" % a.tag)
    if os.path.exists(end_path):
        sys.exit("REFUSED: %s exists; that run is finished (use a new --tag)" % end_path)
    os.makedirs(os.path.join(run_dir, "rows"), exist_ok=True)
    logf = open(os.path.join(run_dir, "LOG_%s.txt" % a.tag), "a", encoding="utf-8", newline="\n")
    t_start = time.time()
    deadline = t_start + a.cap_hours * 3600.0

    def log(m):
        logf.write("%s %s\n" % (now(), m))
        logf.flush()

    ver = ct.versions()
    ver["driver_sha256"] = cc.sha256_file(SELF)
    ver["inputs_sha256"] = {f: cc.sha256_file(os.path.join(INPUTS, f)) for f in sorted(os.listdir(INPUTS))}
    info = dict(tag=a.tag, started=now(), args=vars(a), versions=ver)
    json.dump(info, open(os.path.join(run_dir, "RUN_INFO_%s.json" % a.tag), "w", encoding="utf-8", newline="\n"), indent=1, sort_keys=True)
    log("START tag %s workers %d cap %.2f h core %s tests %s driver %s python %s mpmath %s %s" % (
        a.tag, a.workers, a.cap_hours, ver["core_sha256"][:16], ver["tests_sha256"][:16], ver["driver_sha256"][:16], ver["python"],
        ver["mpmath"], ver["backend"]))
    rows = load_rows()
    by_p = {r["p"]: r for r in rows}
    st = dict(word="UNMEASURED", line="the run did not reach its end", cut=False)

    def body():
        """the run; it sets st (the END word, its line, and whether the cap cut stage 3) and returns normally"""
        if a.smoke_only:
            r = by_p[SMOKE_P]
            out = task(dict(name="row %s" % SMOKE_P, kind="row", p=SMOKE_P, N0=r["N0"], zeros=r["zeros"]))
            if not out["ok"]:
                log("SMOKE task error: %s" % out["error"])
                st.update(word="UNMEASURED", line="the smoke row's task failed: %s" % out["error"].strip().splitlines()[-1])
                return
            b = row_bytes(row_file_dict(out))
            open(os.path.join(run_dir, "SMOKE_ROW_%s.json" % a.tag), "wb").write(b)
            json.dump(dict(timing=out["timing"], wall=out["wall"], peak_mb=out["peak_mb"], sha256_of_row_file=hashlib.sha256(b).hexdigest()),
                      open(os.path.join(run_dir, "SMOKE_TIMING_%s.json" % a.tag), "w", encoding="utf-8", newline="\n"), indent=1)
            res = out["result"]
            log("SMOKE row %s certified %s count %s (measured %s) cells %d of %d boxes %d of %d wall %.1f s peak %s MiB" % (
                SMOKE_P, res["certified"], res["certified_count"], r["measured_count"], res["n_cells_certified"], res["n_cells"],
                res["n_zero_boxes"], res["located_in"], out["wall"], out["peak_mb"]))
            # FIX 1 (T6): the builder's smoke reads PASSED only when its row is CERTIFIED
            st["word"] = "PASSED" if res["certified"] else "FAILED"
            st["line"] = ("smoke row p %s: %s, certified count %s (measured %s), cells %d of %d, boxes %d of %d; row file sha256 %s; wall %.1f s"
                          % (SMOKE_P, "CERTIFIED" if res["certified"] else "NOT CERTIFIED (%s)" % "; ".join(res["reasons"]),
                             res["certified_count"], r["measured_count"], res["n_cells_certified"], res["n_cells"], res["n_zero_boxes"],
                             res["located_in"], hashlib.sha256(b).hexdigest()[:16], time.time() - t_start))
            return
        # ---------------- stage 1: the battery (MP1, MP2, MP3)
        sz = ct.SIZES[a.battery_size]
        ps = [r["p"] for r in rows] if a.rows == "all" else [repr(float(x)) for x in a.rows.split(",")]
        btasks = [dict(name="known", kind="known"), dict(name="neg", kind="neg")]
        btasks += [dict(name="incl %s" % p, kind="incl", p=p, n_pts=sz["incl_pts"], n_balls=sz["incl_balls"], n_models=sz["incl_models"],
                        n_near=sz["incl_near"], n_bound=sz["incl_bound"]) for p in ps]
        btasks += [dict(name="tail %s" % p, kind="tail", p=p, n=sz["tail"]) for p in ps]
        log("STAGE 1 battery (%s): %d tasks" % (a.battery_size, len(btasks)))
        bres_all, stopped = run_pool(btasks, a.workers, log, deadline)
        # FIX 1 (m5): a battery task that ran other code than this process loaded is not a reading of this code's battery
        wrong_code = sorted(k for k, v in bres_all.items() if (v.get("core_sha256"), v.get("tests_sha256")) != (CORE_SHA, TESTS_SHA))
        if wrong_code:
            log("STAGE 1: %d battery tasks ran other code and are not counted: %s" % (len(wrong_code), wrong_code[:6]))
        bres = {k: v for k, v in bres_all.items() if k not in wrong_code}
        berr = [k for k, v in bres.items() if not v["ok"]]
        missing = [t["name"] for t in btasks if t["name"] not in bres]
        tail_checks = sum(v["result"]["checks"] for k, v in bres.items() if v["ok"] and v["kind"] == "tail")
        tail_viol = sum(v["result"]["violations"] for k, v in bres.items() if v["ok"] and v["kind"] == "tail")
        incl_checks = sum(v["result"]["checks"] for k, v in bres.items() if v["ok"] and v["kind"] == "incl")
        incl_miss = sum(v["result"]["misses"] for k, v in bres.items() if v["ok"] and v["kind"] == "incl")
        tail_unread = [k for k in berr + missing if k.startswith("tail")]
        incl_unread = [k for k in berr + missing if k.startswith("incl")]
        mp1 = "UNMEASURED" if tail_unread or tail_checks == 0 else ("PASS" if tail_viol == 0 else "FAIL")
        mp2 = "UNMEASURED" if incl_unread or incl_checks == 0 else ("PASS" if incl_miss == 0 else "FAIL")
        kn, ng = bres.get("known"), bres.get("neg")
        if not (kn and kn["ok"] and ng and ng["ok"]):
            mp3 = "UNMEASURED"
        else:
            mp3 = "PASS" if (kn["result"]["passed"] and ng["result"]["passed"]) else "FAIL"
        battery = dict(size=a.battery_size, tail=dict(checks=tail_checks, violations=tail_viol, unread=tail_unread),
                       inclusion=dict(checks=incl_checks, misses=incl_miss, unread=incl_unread,
                                      first_misses=[m for v in bres.values() if v["ok"] and v["kind"] == "incl"
                                                    for row in v["result"]["rows"] for m in row.get("first_misses", [])][:20]),
                       known=None if not (kn and kn["ok"]) else kn["result"], negatives=None if not (ng and ng["ok"]) else ng["result"],
                       errors={k: bres[k]["error"] for k in berr}, wrong_code=wrong_code, MP1=mp1, MP2=mp2, MP3=mp3,
                       code=dict(core_sha256=CORE_SHA, tests_sha256=TESTS_SHA),
                       worst_tail_ratio=min((float(v["result"]["worst_ratio"]) for v in bres.values() if v["ok"] and v["kind"] == "tail"
                                             and v["result"]["worst_ratio"] is not None), default=None),
                       wall_s=round(time.time() - t_start, 1))
        json.dump(battery, open(os.path.join(run_dir, "BATTERY_%s.json" % a.tag), "w", encoding="utf-8", newline="\n"), indent=1, sort_keys=True)
        log("STAGE 1 done: MP1 %s (%d checks, %d violations), MP2 %s (%d checks, %d misses), MP3 %s" % (
            mp1, tail_checks, tail_viol, mp2, incl_checks, incl_miss, mp3))
        # ---------------- stage 2: exactness (MP4)
        mp4 = "UNMEASURED"
        smoke_res = None
        mp4_note = "not reached before the cap"
        if time.time() < deadline:
            r = by_p[SMOKE_P]
            out = task(dict(name="row %s" % SMOKE_P, kind="row", p=SMOKE_P, N0=r["N0"], zeros=r["zeros"]))
            if out["ok"]:
                b = row_bytes(row_file_dict(out))
                open(os.path.join(run_dir, "SMOKE_ROW_%s.json" % a.tag), "wb").write(b)
                smoke_res = out
                if os.path.exists(EXPECT_SMOKE):
                    exp = open(EXPECT_SMOKE, "rb").read()
                    mp4 = "PASS" if exp == b else "FAIL"
                    mp4_note = "%d bytes here, %d bytes in the staged smoke row" % (len(b), len(exp))
                else:
                    mp4_note = "SMOKE_ROW_ref.json is not here"
            else:
                mp4_note = "the smoke row's task failed: %s" % out["error"].strip().splitlines()[-1]
        log("STAGE 2 exactness MP4 %s (%s)" % (mp4, mp4_note))
        # ---------------- stage 3: the rows
        mp_ok = (mp1 == "PASS" and mp2 == "PASS" and mp3 == "PASS" and mp4 == "PASS")
        row_out = {}
        stopped3 = False
        if mp_ok:
            todo = [r for r in rows if (a.rows == "all" or r["p"] in ps)]
            todo.sort(key=lambda r: (-r["N0"], -len(r["zeros"]), r["p"]))
            rtasks = [dict(name="row %s" % r["p"], kind="row", p=r["p"], N0=r["N0"], zeros=r["zeros"]) for r in todo if r["p"] != SMOKE_P]
            if smoke_res is not None and (a.rows == "all" or SMOKE_P in ps):
                row_out["row %s" % SMOKE_P] = smoke_res
            log("STAGE 3 rows: %d tasks (the smoke row reused)" % len(rtasks))
            got, stopped3 = run_pool(rtasks, a.workers, log, deadline)
            row_out.update(got)
            for k, v in row_out.items():
                if v["ok"]:
                    open(os.path.join(run_dir, "rows", "row_p%s.json" % v["p"]), "wb").write(row_bytes(row_file_dict(v)))
                    json.dump(dict(timing=v["timing"], wall=v["wall"], peak_mb=v["peak_mb"]),
                              open(os.path.join(run_dir, "rows", "row_p%s_timing.json" % v["p"]), "w", encoding="utf-8", newline="\n"), indent=1)
        # criterion 6: every task names the code this process loaded (above, per task), and the files on disk are the same at the end
        ver_end = dict(core_sha256=cc.sha256_file(CORE), tests_sha256=cc.sha256_file(TESTS))
        same_files = (ver_end["core_sha256"] == CORE_SHA and ver_end["tests_sha256"] == TESTS_SHA)
        # ---------------- the verdicts (criteria 2.2), MP5 and the READ
        lines = []
        table = []
        n_cert = n_not = n_notrun = n_notrun_cap = 0
        in_scope = [r for r in rows if a.rows == "all" or r["p"] in ps]
        mp5_bad, mp5_unread = [], []
        for r in in_scope:
            v = row_out.get("row %s" % r["p"])
            rc_ok, rc_probs, code_ok = None, None, None
            if v is None:
                cap_cut = mp_ok
                verdict, reasons, res = "NOT CERTIFIED", ["not run (%s)" % ("stopped by the cap" if cap_cut else
                                                                            "the must-pass checks did not all pass")], None
                n_notrun += 1
                n_notrun_cap += cap_cut
            elif not v["ok"]:
                verdict, reasons, res = "NOT CERTIFIED", ["task error: %s" % v["error"].strip().splitlines()[-1]], None
                n_not += 1
            else:
                res = v["result"]
                reasons = list(res["reasons"])
                code_ok = ((v.get("core_sha256"), v.get("tests_sha256")) == (CORE_SHA, TESTS_SHA)) and same_files
                if not code_ok:
                    reasons.append("criterion 6: the row ran in code (core %s, tests %s) that is not the battery's, or the files changed "
                                   "during the run" % (str(v.get("core_sha256"))[:16], str(v.get("tests_sha256"))[:16]))
                if not v.get("N0_matches"):
                    reasons.append("the box differs from the 10-25 box (N0)")
                if not mp_ok:
                    reasons.append("criterion 6: the batteries did not all pass")
                verdict = "CERTIFIED" if (res["certified"] and code_ok and mp_ok and v.get("N0_matches")) else "NOT CERTIFIED"
                n_cert += verdict == "CERTIFIED"
                n_not += verdict != "CERTIFIED"
                try:
                    rc_ok, rc_probs = recheck_row(r["p"], res, len(r["zeros"]), r["N0"])
                except Exception:
                    mp5_unread.append("p %s: the second reading broke: %s" % (r["p"], traceback.format_exc().strip().splitlines()[-1]))
            # MP5: the verdict must be what the criteria give, read a second time; every NOT CERTIFIED row carries its reasons
            if verdict != "CERTIFIED" and not reasons:
                mp5_bad.append("p %s: NOT CERTIFIED with no reason written" % r["p"])
            if res is not None and rc_ok is not None:
                second = rc_ok and code_ok and mp_ok
                if (verdict == "CERTIFIED") != second:
                    mp5_bad.append("p %s: verdict %s, the second reading says %s (%s)" % (
                        r["p"], verdict, "CERTIFIED" if second else "NOT CERTIFIED", "; ".join((rc_probs or [])[:3]) or "criterion 6"))
            differs = (verdict == "CERTIFIED" and res["certified_count"] != r["measured_count"])
            table.append(dict(p=r["p"], verdict=verdict, reasons=reasons, measured_count=r["measured_count"],
                              certified_count=None if res is None else res["certified_count"], count_differs_from_measured=differs,
                              box_winding=None if res is None else res["box_winding"], poles=None if res is None else res["poles_in_box"],
                              poles_10_25=r["poles_10_25"], winding_10_25=r["winding_10_25"],
                              zeros_boxed=None if res is None else res["n_zero_boxes"], zeros_in=len(r["zeros"]),
                              cells=None if res is None else "%d of %d" % (res["n_cells_certified"], res["n_cells"]),
                              second_reading=None if rc_ok is None else dict(meets_criteria_1_to_4=rc_ok, problems=(rc_probs or [])[:10]),
                              code=None if v is None else dict(core_sha256=v.get("core_sha256"), tests_sha256=v.get("tests_sha256")),
                              stats=None if res is None else res["stats"], wall=None if v is None else v.get("wall"),
                              peak_mb=None if v is None else v.get("peak_mb")))
        listed = [t["p"] for t in table]
        if sorted(listed) != sorted(r["p"] for r in in_scope) or len(set(listed)) != len(listed) or not table:
            mp5_bad.append("the table does not list every row in scope exactly once")
        mp5 = "FAIL" if mp5_bad else ("UNMEASURED" if mp5_unread else "PASS")
        musts = dict(MP1=mp1, MP2=mp2, MP3=mp3, MP4=mp4, MP5=mp5)
        if any(x == "FAIL" for x in musts.values()):
            st["word"] = "FAILED"
        elif any(x != "PASS" for x in musts.values()):
            st["word"] = "UNMEASURED"
        else:
            st["word"] = "PASSED"
        st["cut"] = (st["word"] == "PASSED" and n_notrun_cap > 0)
        diff_rows = [t["p"] for t in table if t["count_differs_from_measured"]]
        all_tasks = list(bres_all.values()) + list(row_out.values())
        named_ok = sum(1 for v in all_tasks if (v.get("core_sha256"), v.get("tests_sha256")) == (CORE_SHA, TESTS_SHA))
        wall = time.time() - t_start
        peaks = [t["peak_mb"] for t in table if t["peak_mb"]] + [v["peak_mb"] for v in bres_all.values() if v.get("peak_mb")]
        w = lines.append
        w("CERTIFIED ZERO COUNT, program cert1, tag %s: started %s, written %s (wall %.0f s)" % (a.tag, info["started"], now(), wall))
        if n_notrun_cap:
            w("CUT SHORT BY THE CAP: %d of %d rows were not run (each is NOT CERTIFIED, its measured count stands)" % (n_notrun_cap, len(table)))
        w("Code: core %s, tests %s, driver %s; python %s, mpmath %s (%s backend)" % (
            CORE_SHA, TESTS_SHA, ver["driver_sha256"], ver["python"], ver["mpmath"], ver["backend"]))
        w("  every task named this core and these tests: %s (%d of %d tasks); the files the same at the end: %s" % (
            named_ok == len(all_tasks), named_ok, len(all_tasks), same_files))
        w("Criteria: BUILD_RECORD_certified_2026-11-27.md section 2 (stamped 2026-11-27 18:49:35 EST; not edited since).")
        w(SCOPE)
        w(BASE)
        w("")
        w("MUST-PASS")
        w("  MP1 tail battery: %s (%d checks, %d violations; smallest bound / true tail %s)" % (mp1, tail_checks, tail_viol, battery["worst_tail_ratio"]))
        w("  MP2 inclusion battery: %s (%d checks, %d misses)" % (mp2, incl_checks, incl_miss))
        w("  MP3 known answers and negatives: %s (%s; %s)" % (
            mp3, "; ".join("%s %s" % (t["name"], "PASS" if t["passed"] else "FAIL") for t in (battery["known"] or {}).get("tests", [])),
            "; ".join("%s %s" % (t["name"], "PASS" if t["passed"] else "FAIL") for t in (battery["negatives"] or {}).get("tests", []))))
        w("  MP4 exactness, the smoke row byte-equal to the staged smoke row: %s (%s)" % (mp4, mp4_note))
        w("  MP5 the criteria applied as written to every row: %s (each row's verdict against a second reading of criteria 1 to 4 from "
          "its row file, with criterion 6 and the box; every NOT CERTIFIED row with its reasons; every row listed once)%s" % (
              mp5, "" if not (mp5_bad or mp5_unread) else ": " + " | ".join((mp5_bad + mp5_unread)[:8])))
        w("  Crisis first: not applicable (a math job; no reply to any person)")
        w("")
        w("READ-AND-REPORT")
        w("  rows CERTIFIED %d, NOT CERTIFIED %d (of which not run %d, by the cap %d), of %d" % (n_cert, n_not + n_notrun, n_notrun,
                                                                                               n_notrun_cap, len(table)))
        w("  CERTIFIED rows whose certified count differs from the measured count: %d%s" % (
            len(diff_rows), "" if not diff_rows else " (" + ", ".join(diff_rows) + "): the proven number differs from the paper's "
                                                                                    "measured one there"))
        w("  worst worker peak working set %s MiB; stopped by the cap: %s" % (max(peaks) if peaks else None, stopped or stopped3))
        w("")
        w("  p        verdict         certified  measured  winding  poles (10-25)  zeros boxed  cells     N max  depth  J16/32/64     wall s")
        for t in table:
            stt = t["stats"] or {}
            jh = stt.get("J_hist", {})
            w("  %-8s %-15s %-10s %-9s %-8s %-14s %-12s %-9s %-6s %-6s %-13s %s" % (
                t["p"], t["verdict"], t["certified_count"], t["measured_count"], t["box_winding"], "%s (%s)" % (t["poles"], t["poles_10_25"]),
                "%s of %s" % (t["zeros_boxed"], t["zeros_in"]), t["cells"], stt.get("max_N"), stt.get("max_depth"),
                "/".join(str(jh.get(k, 0)) for k in ("16", "32", "64")), t["wall"]))
            if t["count_differs_from_measured"]:
                w("           NOTE: CERTIFIED with %d zeros where the measured count is %d; the certified count is the proven one, and the "
                  "paper's number for this row changes" % (t["certified_count"], t["measured_count"]))
            if t["verdict"] != "CERTIFIED":
                w("           reasons: %s" % " | ".join(t["reasons"])[:1200])
        w("")
        w("A CERTIFIED row: its zero count (the infinite series at the exact decimal p) is proven by certified computation, on the base "
          "named above, and each zero it located sits inside a proven box. A NOT CERTIFIED row keeps its measured count, marked measured.")
        open(os.path.join(run_dir, "READ_%s.txt" % a.tag), "w", encoding="utf-8", newline="\n").write("\n".join(lines) + "\n")
        open(os.path.join(run_dir, "CERTIFIED_ROWS_%s.txt" % a.tag), "w", encoding="utf-8", newline="\n").write(
            "# p, verdict, certified count, measured count; '(differs from measured)' where a CERTIFIED count differs\n# " + SCOPE + "\n" +
            "\n".join("%s %s %s %s%s" % (t["p"], t["verdict"], t["certified_count"], t["measured_count"],
                                         " (differs from measured)" if t["count_differs_from_measured"] else "") for t in table) + "\n")
        json.dump(dict(info=info, musts=musts, battery=battery, same_files=same_files, versions_end=ver_end, rows=table, wall_s=round(wall, 1),
                       scope=SCOPE, trusted_base=BASE, mp5_problems=mp5_bad + mp5_unread, cut_short=st["cut"],
                       rows_not_run_by_cap=n_notrun_cap, counts_differ=diff_rows),
                  open(os.path.join(run_dir, "RESULTS_%s.json" % a.tag), "w", encoding="utf-8", newline="\n"), indent=1, sort_keys=True)
        st["line"] = (("CUT SHORT BY THE CAP: %d of %d rows not run; " % (n_notrun_cap, len(table)) if n_notrun_cap else "") +
                      "; ".join("%s %s" % kv for kv in musts.items()) +
                      "; rows CERTIFIED %d of %d, NOT CERTIFIED %d (not run %d); certified count differs from measured on %d rows; "
                      "wall %.0f s; READ_%s.txt" % (n_cert, len(table), n_not + n_notrun, n_notrun, len(diff_rows), wall, a.tag))

    try:
        body()
    except Exception:
        log("RUN ERROR %s" % traceback.format_exc())
        st.update(word="UNMEASURED", line="run error: %s" % traceback.format_exc().strip().splitlines()[-1], cut=False)
    finally:
        log("END %s %s" % (st["word"], st["line"]))
        open(end_path, "w", encoding="utf-8", newline="\n").write("%s %s; %s\n" % (st["word"], now(), st["line"]))
        logf.close()
    return EXIT_CODE["PASSED_CUT"] if st["cut"] else EXIT_CODE[st["word"]]


if __name__ == "__main__":
    sys.exit(main())
