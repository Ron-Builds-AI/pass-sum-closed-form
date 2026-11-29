"""Step 4 (job cert2): the batteries. Tail, inclusion, known answers, planted negatives, compare plants.

The reference values come from separate code (ref_*, below): each term from its closed form
A_n(s) = rising(s, n)/n! and 2^(n+u) = exp(L (n + u)), at 768 bits, summed far past N. It shares no
line with the core's recurrences. The functions take the loaded core module as their first argument,
so the battery tests exactly the code the rows run.
"""
import copy
import json
import math
import os
import random
from fractions import Fraction

from flint import acb, arb, ctx, fmpq

REF_PREC = 768
CERT1_ROW_FOR_PLANTS = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "program1", "run_cert1", "rows", "row_p-3.05.json")


# ---------------------------------------------------------------------------------------------------
# The reference (separate code)
# ---------------------------------------------------------------------------------------------------

def _A_ref(s, n):
    if n < 0:
        return acb(0)
    if n == 0:
        return acb(1)
    return s.rising(n) / arb.fac_ui(n)


def ref_terms(pq, ux, uy, n_from, n_to):
    """sum of Q_n(s) rho_n(u) for n_from <= n <= n_to at u = ux + i uy (exact Fractions), at REF_PREC bits."""
    old = ctx.prec
    ctx.prec = REF_PREC
    try:
        L = arb.const_log2()
        u = acb(arb(fmpq(ux.numerator, ux.denominator)), arb(fmpq(uy.numerator, uy.denominator)))
        s = u + arb(fmpq(pq.numerator, pq.denominator))
        tot = acb(0)
        a2 = _A_ref(s, n_from - 2)
        a1 = _A_ref(s, n_from - 1)
        for n in range(n_from, n_to + 1):
            a = _A_ref(s, n)
            tot += (a + 4 * a1 + a2) / (((u + n) * L).exp() - 1)
            a2, a1 = a1, a
    finally:
        ctx.prec = old
    return tot


def ref_phi(pq, ux, uy, n_to=460):
    v = ref_terms(pq, ux, uy, 0, n_to)
    e = arb(0, 2.0 ** -300)
    return v + acb(e, e)


def ref_dphi(pq, ux, uy, n_to=460):
    h = Fraction(1, 1 << 150)
    a = ref_terms(pq, ux + h, uy, 0, n_to)
    b = ref_terms(pq, ux - h, uy, 0, n_to)
    old = ctx.prec
    ctx.prec = REF_PREC
    try:
        v = (a - b) * (1 << 149)
    finally:
        ctx.prec = old
    e = arb(0, 2.0 ** -250)        # the difference's own error is about h^2 f'''/6, near 2^-300 times a modest number
    return v + acb(e, e)


def frac(x, bits=80):
    """A float as an exact Fraction on a grid of 2^-bits."""
    return Fraction(round(x * (1 << 60)), 1 << 60)


def as_acb(ux, uy):
    return acb(arb(fmpq(ux.numerator, ux.denominator)), arb(fmpq(uy.numerator, uy.denominator)))


def rand_point(core, rng, pq, N0, min_site=0.05):
    for _ in range(1000):
        x = rng.uniform(-N0 - 0.5, 2.0)
        y = rng.uniform(-2.5 * core.PER_FLOAT, 2.5 * core.PER_FLOAT)
        n = max(0, round(-x))
        k = round(y / core.PER_FLOAT)
        if math.hypot(x + n, y - k * core.PER_FLOAT) >= min_site:
            return frac(x), frac(y)
    raise RuntimeError("no point")


# ---------------------------------------------------------------------------------------------------
# MP1: the tail battery, one row
# ---------------------------------------------------------------------------------------------------

def tail_battery_row(core, p_str, n_points, seed):
    core.setup()
    rng = random.Random(seed)
    pq = Fraction(p_str)
    fn = core.PhiFn(pq)
    N0 = math.ceil(pq + 12)
    checks = 0
    violations = []
    invalid = 0
    min_ratio = None
    for _ in range(n_points):
        ux, uy = rand_point(core, rng, pq, N0)
        u = as_acb(ux, uy)
        first = fn.choose_N(u, arb(2) ** (-20))
        if first is None:
            invalid += 1
            continue
        for extra in (0, 8, 40, 96):
            N = first[0] + extra
            for hw in (0.0, 2.0 ** -10, 0.05):
                S = u if hw == 0.0 else core.square(u, hw)
                tau = fn.tail_over(S, N)
                if tau is None:
                    invalid += 1
                    continue
                pts = [(ux, uy)]
                if hw:
                    h = frac(hw * 0.999)
                    pts += [(ux - h, uy + h), (ux + h, uy - h), (ux - h, uy - h)]
                for (ax, ay) in pts:
                    true_tail = ref_terms(pq, ax, ay, N + 1, 4 * N + 200)
                    checks += 1
                    lo = true_tail.abs_lower()
                    if not (tau >= lo):
                        violations.append({"p": p_str, "u": [float(ax), float(ay)], "N": N, "hw": hw})
                    elif lo > 0:
                        r = float((tau / lo).lower())
                        if min_ratio is None or r < min_ratio:
                            min_ratio = r
    return {"p": p_str, "checks": checks, "violations": violations, "invalid": invalid, "min_ratio": min_ratio}


# ---------------------------------------------------------------------------------------------------
# MP2: the inclusion battery, one row
# ---------------------------------------------------------------------------------------------------

def inclusion_battery_row(core, p_str, n_points, seed, plant=None):
    """plant=None: the real check. plant='no_remainder_deg2': the piece model is built with a planted
    fault (degree 2, remainder dropped); the misses it gives are returned so the caller can require > 0."""
    core.setup()
    rng = random.Random(seed)
    pq = Fraction(p_str)
    fn = core.PhiFn(pq)
    N0, xs, ys = core.row_grid(pq)
    checks = 0
    misses = []
    unusable = 0
    closest = 0.0

    def check(kind, enc, ref, where):
        nonlocal checks, closest
        checks += 1
        if not enc.contains(ref):
            misses.append({"p": p_str, "kind": kind, "where": where})
            return
        rad = max(float(enc.real.rad()), float(enc.imag.rad()))
        if rad > 0:
            dx = abs(float((ref.real - enc.real.mid()).mid()))
            dy = abs(float((ref.imag - enc.imag.mid()).mid()))
            closest = max(closest, max(dx / float(enc.real.rad()) if float(enc.real.rad()) > 0 else 0.0,
                                       dy / float(enc.imag.rad()) if float(enc.imag.rad()) > 0 else 0.0))

    if plant is None:
        # points, far from and near to sites
        for it in range(n_points):
            ux, uy = rand_point(core, rng, pq, N0)
            u = as_acb(ux, uy)
            check("Phi at a point", fn.point(u), ref_phi(pq, ux, uy), [float(ux), float(uy)])
            got = fn.value_deriv(u)
            check("value_deriv at a point, Phi", got[0], ref_phi(pq, ux, uy), [float(ux), float(uy)])
            check("value_deriv at a point, Phi'", got[1], ref_dphi(pq, ux, uy), [float(ux), float(uy)])
        for it in range(n_points):
            n = rng.randrange(0, N0 + 1)
            k = rng.randrange(-2, 3)
            off = Fraction(1, 1 << rng.choice((4, 10, 24, 40)))
            ang = rng.uniform(0, 2 * math.pi)
            ux = Fraction(-n) + frac(math.cos(ang)) * off
            uy = frac(k * core.PER_FLOAT) + frac(math.sin(ang)) * off
            u = as_acb(ux, uy)
            try:
                v = fn.point(u)
            except core.Refuse:
                unusable += 1
                continue
            check("Phi near a site", v, ref_phi(pq, ux, uy), [float(ux), float(uy)])
        # squares
        for it in range(n_points):
            for hw in (2.0 ** -60, 2.0 ** -20, 2.0 ** -8, 0.05, 0.2):
                ux, uy = rand_point(core, rng, pq, N0, min_site=3.2 * hw + 0.02)
                u = as_acb(ux, uy)
                S = core.square(u, hw)
                h = frac(hw * 0.999) if hw > 1e-15 else Fraction(round(hw * 0.999 * (1 << 80)), 1 << 80)
                pts = [(ux, uy), (ux + h, uy + h), (ux - h, uy + h), (ux + h, uy - h), (ux - h, uy - h),
                       (ux + h * Fraction(rng.randrange(-99, 100), 100), uy + h * Fraction(rng.randrange(-99, 100), 100))]
                got = fn.wide(S, arb(2) ** (-90))
                if got is None:
                    unusable += 1
                else:
                    val, tau, N = got
                    t = arb(0, core.up_float(tau))
                    enc = val + acb(t, t)
                    for (ax, ay) in pts:
                        check("Phi over a square, half-width %g" % hw, enc, ref_phi(pq, ax, ay), [float(ax), float(ay)])
                if hw <= 2.0 ** -8:
                    gd = fn.value_deriv(S)
                    if gd is None:
                        unusable += 1
                    else:
                        for (ax, ay) in pts[:4]:
                            check("value_deriv over a square, Phi, half-width %g" % hw, gd[0], ref_phi(pq, ax, ay), [float(ax), float(ay)])
                            check("value_deriv over a square, Phi', half-width %g" % hw, gd[1], ref_dphi(pq, ax, ay), [float(ax), float(ay)])

    # piece models on the row's own grid lines
    lay = core.Layout(**core.CELL_LAYOUT)
    if plant is not None:
        lay.plant = "no_remainder"
    stats = core.new_stats()
    made = 0
    tries = 0
    while made < n_points and tries < 40 * n_points:
        tries += 1
        vertical = rng.random() < 0.7
        if vertical:
            x = xs[rng.randrange(len(xs))]
            y = frac(rng.uniform(ys[0][1], ys[-1][1]))
        else:
            x = frac(rng.uniform(float(xs[0]), float(xs[-1])))
            y = frac(ys[rng.randrange(len(ys))][1])
        m = as_acb(x, y)
        m = acb(m.real.mid(), m.imag.mid())
        x = Fraction(int(m.real.man_exp()[0]) * Fraction(2) ** int(m.real.man_exp()[1]))
        y = Fraction(int(m.imag.man_exp()[0]) * Fraction(2) ** int(m.imag.man_exp()[1]))
        dist = fn.site_dist(float(x), float(y))
        rho_f = min(lay.rho_max, lay.site_frac * dist)
        r = Fraction(round(lay.q * rho_f * rng.choice((1.0, 0.6, 0.3)) * (1 << 40)), 1 << 40)
        if r <= 0:
            continue
        r_arb = core.arb_fr(r)
        if plant is None:
            patch = core.build_patch(fn, m, r_arb, rho_f, lay, stats)
        else:
            saved = core.DEGREES
            core.DEGREES = (2,)
            try:
                # the planted fault: degree 2 forced by accepting any remainder, then the remainder dropped
                patch = _planted_patch(core, fn, m, r_arb, rho_f, lay, stats)
            finally:
                core.DEGREES = saved
        if isinstance(patch, str):
            continue
        made += 1
        for it in range(4):
            tt = Fraction(rng.randrange(-1000, 1001), 1000) * r * Fraction(999, 1000)
            if it == 0:
                tt = r * Fraction(999, 1000)
            if it == 1:
                tt = -r * Fraction(999, 1000)
            hx, hy = (Fraction(0), tt) if vertical else (tt, Fraction(0))
            H = as_acb(hx, hy)
            check("piece model at a point", patch.enclose(H), ref_phi(pq, x + hx, y + hy), [float(x + hx), float(y + hy)])
        # a sub-piece as a rectangle: the reference at three points inside it
        lo, hi = sorted((Fraction(rng.randrange(-900, 901), 1000) * r, Fraction(rng.randrange(-900, 901), 1000) * r))
        if hi - lo > 0:
            mid, half = (lo + hi) / 2, (hi - lo) / 2
            tb = core.arb_fr(mid) + arb(0, core.up_float(core.arb_fr(half)))
            H = acb(arb(0), tb) if vertical else acb(tb, arb(0))
            enc = patch.enclose(H)
            for tt in (lo, hi, lo + (hi - lo) * Fraction(rng.randrange(1, 100), 100)):
                hx, hy = (Fraction(0), tt) if vertical else (tt, Fraction(0))
                check("piece enclosure over a sub-piece", enc, ref_phi(pq, x + hx, y + hy), [float(x + hx), float(y + hy)])
    return {"p": p_str, "checks": checks, "misses": misses[:20], "n_misses": len(misses), "unusable": unusable,
            "closest": closest, "models": made}


def _planted_patch(core, fn, m, r_arb, rho_f, lay, stats):
    """The core's patch with a planted fault: degree 2 and the remainder thrown away."""
    S = core.square(m, rho_f)
    got = fn.wide(S, arb(2) ** (-90))
    if got is None:
        return "wide"
    val, tau, N = got
    coeffs = fn.taylor(m, 2, N)
    return core.Patch(m, r_arb, coeffs, core.up_float(tau), N, tau, S)


# ---------------------------------------------------------------------------------------------------
# MP3: known answers and planted negatives
# ---------------------------------------------------------------------------------------------------

def _pow2(x):
    return (x * arb.const_log2()).exp()


def known_and_negatives(core):
    core.setup()
    out = []
    PER = core.per_ball()
    PF = core.PER_FLOAT

    def add(name, ok, detail):
        out.append({"name": name, "pass": bool(ok), "detail": str(detail)[:400]})

    def ycut(mult):
        return (PER * mult, PF * float(mult))

    def yex(v):
        return (core.arb_fr(Fraction(v)), float(Fraction(v)))

    def run(fn, xs, ys, sites, starts, search=True):
        def site_of(i, j):
            return sites.get((i, j))
        return core.certify_grid(fn, [Fraction(x) for x in xs], ys, site_of, starts, search=search, search_grid=(5, 12))

    half = arb(0.5)
    # KA1: three zeros over 2^u - 1, two stacked cells; the poles at 0 and i PER
    z1, z2, z3 = acb("0.3", "0.7"), acb("-0.2", "-1.1"), acb("0.15", "2.0")
    f1 = core.GenFn(lambda x: (x - z1) * (x - z2) * (x - z3) / (_pow2(x) - 1), [(0.0, 0.0), (0.0, PF), (0.0, -PF)], "KA1")
    present = {"n": 0, "k": 0, "status": "present", "why": "by construction"}
    r = run(f1, ["-1/2", "1/2"], [ycut(-half), ycut(half), ycut(3 * half)],
            {(0, 0): present, (0, 1): dict(present, k=1)}, [0.3 + 0.7j, -0.2 - 1.1j, 0.15 + 2.0j])
    counts = [c["count"] for c in r["cells"]]
    add("KA1 three zeros over 2^u - 1, two stacked cells: counts 3 and 0", r["certified"] and counts == [3, 0]
        and [c["W"] for c in r["cells"]] == [2, -1] and r["n_zero_boxes"] == 3, (r["certified"], counts, r["reasons"]))

    # KA2: one term of Phi, Q_4(s) rho_4(u) at p = 3/2: zeros u = -3/2, -5/2, (-17 + sqrt 241)/2 - 7/2; pole u = -4
    pq = Fraction(3, 2)
    def f2f(x):
        s = x + core.arb_fr(pq)
        a2 = s * (s + 1) / 2
        a3 = a2 * (s + 2) / 3
        a4 = a3 * (s + 3) / 4
        return (a4 + 4 * a3 + a2) / (_pow2(x) * 16 - 1)
    f2 = core.GenFn(f2f, [(-4.0, 0.0), (-4.0, PF), (-4.0, -PF)], "KA2")
    st, why = core.pole_status(pq, 4, 0)
    root = (-17 + math.sqrt(241)) / 2 - 2 - 1.5
    r = run(f2, ["-9/2", "-7/2", "-2", "-1"], [ycut(-half), ycut(half)],
            {(0, 0): {"n": 4, "k": 0, "status": st, "why": why}}, [root + 0j, -2.5 + 0j, -1.5 + 0j])
    counts = [c["count"] for c in r["cells"]]
    add("KA2 one term of Phi (n = 4, p = 3/2): counts 1, 1, 1 with the pole shown present", r["certified"] and counts == [1, 1, 1]
        and st == "present" and [c["W"] for c in r["cells"]] == [0, 1, 1], (r["certified"], counts, st, r["reasons"]))

    # KA3: 2^u - 3, zeros log2(3) + i k PER, two stacked cells; found by the search alone (no starting points)
    f3 = core.GenFn(lambda x: _pow2(x) - 3, [], "KA3")
    r = run(f3, ["1", "2"], [ycut(-half), ycut(half), ycut(3 * half)], {}, [])
    counts = [c["count"] for c in r["cells"]]
    add("KA3 2^u - 3, two stacked cells: counts 1 and 1, both zeros found by the search", r["certified"] and counts == [1, 1]
        and r["zeros_from_search"] == 2, (r["certified"], counts, r["reasons"]))

    # KA4: u^2 + 1 on a square with exact cuts: two zeros, winding 2
    f4 = core.GenFn(lambda x: x * x + 1, [], "KA4")
    r = run(f4, ["-2", "2"], [yex(-2), yex(2)], {}, [1j, -1j])
    add("KA4 u^2 + 1 on [-2, 2]^2: count 2", r["certified"] and r["cells"][0]["count"] == 2 and r["box_winding"] == 2,
        (r["certified"], r["cells"][0]["count"], r["reasons"]))

    # KA5: a cell holding only a pole: 1/(2^u - 1), winding -1, count 0
    f5 = core.GenFn(lambda x: 1 / (_pow2(x) - 1), [(0.0, 0.0)], "KA5")
    r = run(f5, ["-1/2", "1/2"], [ycut(-half), ycut(half)], {(0, 0): present}, [])
    add("KA5 1/(2^u - 1): winding -1, one pole, count 0", r["certified"] and r["cells"][0]["W"] == -1 and r["cells"][0]["count"] == 0,
        (r["certified"], r["cells"][0]["W"], r["reasons"]))

    # KA6: a turned linear function, every quadrant crossed: (1 + i) u on [-1, 1]^2, and four cells round it
    f6 = core.GenFn(lambda x: x * acb(1, 1), [], "KA6")
    r = run(f6, ["-1", "1/3", "1"], [yex(-1), yex(Fraction(1, 7)), yex(1)], {}, [0j])
    counts = [c["count"] for c in r["cells"]]
    add("KA6 (1 + i) u on four cells: the zero counted in its own cell only", r["certified"] and counts == [1, 0, 0, 0],
        (r["certified"], counts, r["reasons"]))

    # negatives
    lay = core.Layout(**core.CELL_LAYOUT)
    fz = core.GenFn(lambda x: x - arb("0.25"), [], "N")

    def refuses(fn, a, b):
        try:
            core.edge_arg_change(fn, a, b, lay, core.new_stats())
            return False, "no refusal"
        except core.Refuse as e:
            return True, str(e)

    ok, why = refuses(fz, acb(-1), acb(1))
    add("an edge along the real axis through the zero 1/4 refuses", ok, why)
    ok, why = refuses(fz, acb(arb("0.25"), -1), acb(arb("0.25"), 1))
    add("an edge along x = 1/4 through the zero refuses", ok, why)
    ok, why = refuses(f5, acb(-0.5), acb(0.5))
    add("an edge through the pole of 1/(2^u - 1) refuses", ok, why)
    r = run(fz, ["-1", "1"], [yex(-1), yex(0), yex(1)], {}, [0.25 + 0j])
    add("a grid whose row cut runs through a zero is not certified", not r["certified"], r["reasons"])

    # Phi itself: the edge Im u = 0 through Phi's real zero of row p = 3 (near s = -12.3147)
    phi3 = core.PhiFn(Fraction(3))
    ok, why = refuses(phi3, acb(-15.5), acb(-14.5))
    add("Phi, p = 3: the edge Im u = 0 from -15.5 to -14.5, through its real zero, refuses", ok, why)

    # Krawczyk negatives
    phim = core.PhiFn(Fraction("-3.05"))
    ix, iy = core.to_grid(acb(1, 1))
    ok, info = core.krawczyk(phim, ix, iy, -20)
    add("a square round no zero fails (Phi, p = -3.05, u = 1 + i)", not ok, info)
    ix, iy = core.to_grid(acb("0.4", "-0.4"))
    ok, info = core.krawczyk(f1, ix, iy, -20)
    add("a square round no zero fails (KA1 at 0.4 - 0.4i)", not ok, info)
    a_, b_ = arb("0.1"), arb("0.101")
    ftwo = core.GenFn(lambda x: (x - a_) * (x - b_), [], "two")
    ix, iy = core.to_grid(acb(arb("0.1005").mid(), 0))
    ok, info = core.krawczyk(ftwo, ix, iy, -9)
    add("a square holding two zeros 1/1000 apart fails, centred between them", not ok, info)
    ix, iy = core.to_grid(acb(arb("0.1002").mid(), 0))
    ok, info = core.krawczyk(ftwo, ix, iy, -9)
    add("a square holding two zeros fails, centred off their midpoint", not ok, info)
    ix, iy = core.to_grid(acb(arb("0.1").mid(), 0))
    ok, info = core.krawczyk(ftwo, ix, iy, -14)
    add("control: a small square round one of the two zeros succeeds", ok, info)
    fdbl = core.GenFn(lambda x: (x - a_) * (x - a_), [], "double")
    ix, iy = core.to_grid(acb(arb("0.1").mid(), 0))
    ok, info = core.krawczyk(fdbl, ix, iy, -20)
    add("a square on a double zero fails, centred on it", not ok, info)
    ix, iy = core.to_grid(acb(arb("0.10001").mid(), 0))
    ok, info = core.krawczyk(fdbl, ix, iy, -10)
    add("a square on a double zero fails, centred off it", not ok, info)

    # fix 1 (fault M1 of the check): the zero must lie in the RECORDED square of half-width exactly 2^w_log2, not
    # only in the slightly larger ball Arb builds (radius about 2^w_log2 (1 + 2^-29)). f(u) = u - z0, centre 0.
    for axis in ("real", "imaginary"):
        for sign, must_prove in ((1, False), (-1, True)):
            z0f = Fraction(1, 2 ** 60) * (1 + Fraction(sign, 2 ** 31))
            z0b = core.arb_fr(z0f)
            z0 = acb(z0b, 0) if axis == "real" else acb(0, z0b)
            fz0 = core.GenFn(lambda x, z0=z0: x - z0, [], "M1")
            ok, info = core.krawczyk(fz0, 0, 0, -60)
            xlo, xhi, ylo, yhi = core.box_bounds({"ix": 0, "iy": 0, "w_log2": -60})
            in_rec = xlo <= z0f <= xhi
            if must_prove:
                add("control: a zero at 2^-60 (1 - 2^-31) on the %s axis, just inside the recorded square of half-width 2^-60, succeeds" % axis,
                    ok and in_rec, (ok, in_rec, info))
            else:
                add("a zero at 2^-60 (1 + 2^-31) on the %s axis, outside the recorded square but inside Arb's rounded-up one, fails" % axis,
                    (not ok) and (not in_rec), (ok, in_rec, info))

    # a cell short of a zero: two zeros, one starting point, the search switched off
    r = run(f4, ["-2", "2"], [yex(-2), yex(2)], {}, [1j], search=False)
    add("a cell holding two zeros with one square and no search is not certified", (not r["certified"])
        and r["cells"][0]["count"] == 2 and r["cells"][0]["n_boxes"] == 1, r["cells"][0]["reasons"])
    # the same squares twice do not count twice
    r = run(f4, ["-2", "2"], [yex(-2), yex(2)], {}, [1j, 1j + 1e-9], search=False)
    add("the same zero from two starting points is counted once (overlapping squares)", (not r["certified"])
        and r["cells"][0]["n_boxes"] == 1, r["cells"][0]["reasons"])

    # an undecided site: p chosen so that Q_4 at the site is 0 to far past the working precision
    old = ctx.prec
    ctx.prec = 1200
    try:
        n = 4
        v = (-(4 * n + 1) + arb(12 * n * n + 12 * n + 1).sqrt()) / 2       # a real zero of Q_n in v = s + n - 2
        sroot = v - n + 2
        me = sroot.mid().man_exp()
        s_exact = Fraction(int(me[0])) * Fraction(2) ** int(me[1])
        s_exact = Fraction(round(s_exact * (1 << 900)), 1 << 900)
    finally:
        ctx.prec = old
    p_bad = s_exact + n
    st, why = core.pole_status(p_bad, n, 0)
    add("a site where Q_n is 0 to 900 bits but p is not whole is undecided", st == "undecided", (st, why))
    f7 = core.GenFn(lambda x: (x - z1) / (_pow2(x) - 1), [(0.0, 0.0)], "KA1b")
    r = run(f7, ["-1/2", "1/2"], [ycut(-half), ycut(half)],
            {(0, 0): {"n": 0, "k": 0, "status": "undecided", "why": "planted"}}, [0.3 + 0.7j])
    add("an undecided site leaves its cell and the grid not certified", (not r["certified"]) and not r["cells"][0]["certified"],
        r["cells"][0]["reasons"])
    # whole p: the exact arithmetic finds the removable sites of row p = 3 (Q_n(3 - n) = 0 for n = 3..15) and no others
    absent = [n for n in range(0, 16) if core.pole_status(Fraction(3), n, 0)[0] == "absent"]
    add("whole p = 3: the sites n = 3 to 15, k = 0 are absent by exact arithmetic, n = 0, 1, 2 present",
        absent == list(range(3, 16)), absent)
    st, why = core.pole_status(Fraction(3), 5, 1)
    add("whole p = 3, k = 1: the site is present (ball)", st == "present", (st, why))
    return {"tests": out, "passed": all(t["pass"] for t in out)}


# ---------------------------------------------------------------------------------------------------
# MP3, the compare plants: planted differences in a copy of a cert1 row must each be caught
# ---------------------------------------------------------------------------------------------------

def compare_plants(cmp, grid_bits):
    out = []

    def add(name, ok, detail):
        out.append({"name": name, "pass": bool(ok), "detail": str(detail)[:400]})

    theirs = json.load(open(CERT1_ROW_FOR_PLANTS))
    sh = cmp.CERT1_UNIT_BITS - grid_bits
    # a step 4 shaped row made from the cert1 row itself: the same cells, and squares of half-width 2^-60
    # centred on the cert1 boxes' centres rounded to the step 4 grid
    mine = {"p": "-3.05", "certified": True, "count_sum": theirs["certified_count"], "box_winding": theirs["box_winding"],
            "poles_in_box": theirs["poles_in_box"], "n_cells": theirs["n_cells"], "N0": theirs["N0"],
            "grid_bits": grid_bits, "cells": [], "zeros": []}
    for c in theirs["cells"]:
        mine["cells"].append({k: c[k] for k in ("i", "j", "W", "P", "count", "pole", "site", "n_boxes")})
    for z in theirs["zeros"]:
        b = [int(v) for v in z["u_box_units"]]
        mine["zeros"].append({"cell": list(z["cell"]), "ix": ((b[0] + b[1]) // 2) >> sh, "iy": ((b[2] + b[3]) // 2) >> sh,
                              "w_log2": -60})
    base = cmp.compare_row(mine, theirs)
    add("control: the copy agrees with cert1's row", base["word"] == "AGREES" and not base["differences"]
        and base["boxes_met"] == len(theirs["zeros"]), base["differences"][:3])

    def plant(name, change, expect):
        m = copy.deepcopy(mine)
        t = copy.deepcopy(theirs)
        change(m, t)
        res = cmp.compare_row(m, t)
        hit = [d for d in res["differences"] if expect in d]
        add(name, res["word"] == "DIFFERS" and hit, (res["word"], res["differences"][:3]))

    def ch_count(m, t):
        m["cells"][7]["count"] += 1
        m["count_sum"] += 1
    plant("a cell count off by one is caught", ch_count, "count")

    def ch_w(m, t):
        m["cells"][3]["W"] -= 1
    plant("a cell winding off by one is caught", ch_w, "winding")

    def ch_pole(m, t):
        i = [k for k, c in enumerate(m["cells"]) if c["pole"] == "present"][0]
        m["cells"][i]["pole"] = "absent"
    plant("a changed pole word is caught", ch_pole, "pole word")

    def ch_move(m, t):
        m["zeros"][5]["ix"] += 1 << (grid_bits - 50)
    plant("a square moved by 2^-50 is caught", ch_move, "meets 0 cert1 boxes")

    def ch_drop(m, t):
        m["zeros"].pop(9)
    plant("a missing square is caught", ch_drop, "is met by 0 step 4 squares")

    def ch_cell(m, t):
        m["zeros"][2]["cell"] = [m["zeros"][2]["cell"][0] + 1, m["zeros"][2]["cell"][1]]
    plant("a square filed under the wrong cell is caught", ch_cell, "another cell")

    def ch_boxw(m, t):
        m["box_winding"] += 1
    plant("a box winding off by one is caught", ch_boxw, "box winding")

    def ch_their(m, t):
        t["cells"][11]["count"] += 1
    plant("a change on cert1's side is caught too", ch_their, "count")

    def ch_unc(m, t):
        m["certified"] = False
    m2 = copy.deepcopy(mine)
    ch_unc(m2, None)
    res = cmp.compare_row(m2, theirs)
    add("a row step 4 did not certify reads NOT REACHED, never AGREES", res["word"] == "NOT REACHED", res["word"])
    return {"tests": out, "passed": all(t["pass"] for t in out)}
