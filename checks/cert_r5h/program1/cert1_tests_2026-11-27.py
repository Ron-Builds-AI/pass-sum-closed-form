# cert1_tests_2026-11-27.py (program cert1, 2026-11-27): the test batteries of the certified zero count. Each one is a must-pass check.
#   tail       the tail bound (in-path form and the standalone box form) against the true tail, plain mpmath at 60 digits, terms N+1 .. 4N
#   inclusion  Phi and Phi' at random points and on small balls, and the patch models on random cell edges, against 60-digit references
#   known      three test functions built from the same parts, with known zeros and poles, run through the same counting code
#   negatives  an edge through a zero refuses; a Krawczyk box around no zero fails; a box holding two zeros fails; a double zero fails;
#              a cell with a zero left out of the list is not certified; an undecided pole leaves its cell not certified
# FIX 1 (2026-11-27): inclusion also checks the core's guarded mpmath values (outside_pieces, T1), points 2^-4 to 2^-70 from a site and
# balls of radius 2^-40 to 1/8 with the reference on their boundary (phi_ref_hp at 456 bits, T5); known adds KA5, whose winding comes
# from the corner steps alone (T4); negatives add a half-width of 1 unit (m6) and Y = 0 (m7). Inside the driver this file tests the
# driver's one copy of the core (m5).
# usage: python -B cert1_tests_2026-11-27.py --battery tail|inclusion|known|negatives|all [--size small|large] [--rows all|p,p,...] [--out f]
# The references are plain mpmath (not a certified path): they are what the certified enclosures are checked against.
import argparse, hashlib, json, os, random, sys, time, types
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
CORE_PATH = os.path.join(HERE, "cert1_core_2026-11-27.py")
if getattr(sys.modules.get("cert_core"), "LOADED_SHA256", None):
    # FIX 1 (m5): inside the driver there is one core per process, loaded from bytes the driver hashed; the batteries test that copy
    cc = sys.modules["cert_core"]
else:
    with open(CORE_PATH, "rb") as _f:
        _src = _f.read()
    cc = types.ModuleType("cert_core")
    cc.__file__ = CORE_PATH
    cc.LOADED_SHA256 = hashlib.sha256(_src).hexdigest()
    exec(compile(_src, CORE_PATH, "exec"), cc.__dict__)
import mpmath as mp

F, ONE = cc.F, cc.ONE
mp.mp.prec = F + 200    # inputs and sums of inputs are exact; each reference series itself runs at 60 digits (phi_ref)
INPUTS = os.path.normpath(os.path.join(HERE, "..", "inputs", "zero_map_2026-10-25.json"))


def row_ps():
    d = json.load(open(INPUTS, encoding="utf-8"))
    return [repr(b["p"]) for b in d["boxes"]]


# ----------------------------------------------------------------------------------------------------------- references (plain mpmath)
def to_mp(units):
    with mp.workprec(F + 200):
        return mp.mpf(units) / mp.mpf(2) ** F


def phi_ref(sre, sim, p, nterms, dps=60, n_from=0):
    """sum over n_from <= n <= nterms of Q_n rho_n and of its s-derivative, at dps digits; sre, sim, p as mpf (exact inputs)"""
    with mp.workdps(dps):
        s = mp.mpc(sre, sim)
        L = mp.log(2)
        A0, A1, A2 = mp.mpc(1), mp.mpc(0), mp.mpc(0)
        D0, D1, D2 = mp.mpc(0), mp.mpc(0), mp.mpc(0)
        Fs, G = mp.mpc(0), mp.mpc(0)
        for n in range(nterms + 1):
            if n >= n_from:
                em = mp.expm1(L * (n + s - p))
                rho = 1 / em
                Q = A0 + 4 * A1 + A2
                Fs += Q * rho
                G += (D0 + 4 * D1 + D2) * rho - Q * L * (em + 1) * rho * rho
            An = A0 * (s + n) / (n + 1)
            Dn = D0 * (s + n) / (n + 1) + A0 / (n + 1)
            A2, A1, A0 = A1, A0, An
            D2, D1, D0 = D1, D0, Dn
        return Fs, G


def phi_ref_hp(ux_mp, uy_mp, p_frac, nterms, bits=F + 200):
    """FIX 1 (T5): the same sum and its derivative near a site, every step at `bits` bits from exact inputs: u = s - p is passed
    itself, so n + u and the factors s + j (p + j + u) keep their small size exactly (phi_ref rounds s to 60 digits first, which near a
    site at 2^-70 would lose about 126 bits of n + u)"""
    with mp.workprec(bits):
        u = mp.mpc(ux_mp, uy_mp)
        p = mp.mpf(p_frac.numerator) / p_frac.denominator
        L = mp.log(2)
        A0, A1, A2 = mp.mpc(1), mp.mpc(0), mp.mpc(0)
        D0, D1, D2 = mp.mpc(0), mp.mpc(0), mp.mpc(0)
        Fs, G = mp.mpc(0), mp.mpc(0)
        for n in range(nterms + 1):
            em = mp.expm1(L * (n + u))
            rho = 1 / em
            Q = A0 + 4 * A1 + A2
            Fs += Q * rho
            G += (D0 + 4 * D1 + D2) * rho - Q * L * (em + 1) * rho * rho
            sn = (p + n) + u
            An = A0 * sn / (n + 1)
            Dn = D0 * sn / (n + 1) + A0 / (n + 1)
            A2, A1, A0 = A1, A0, An
            D2, D1, D0 = D1, D0, Dn
        return Fs, G


def outside_pieces(rng, npts=200):
    """FIX 1 (T1): the transcendental values the core takes from mpmath, after its guard, against plain mpmath at 900 bits: exp at the
    point 2^-250 (where iv.exp alone misses) and at random points and thin intervals; L, pi, PER, the six cut balls and the 112 roots of
    unity. Returns (checks, misses, notes)."""
    checks = misses = 0
    notes = []
    with mp.workprec(900):
        pts = [(mp.mpf(2) ** -250, mp.mpf(2) ** -250)]
        for _ in range(npts):
            a = mp.mpf(rng.randrange(-400 << 64, 8 << 64)) / mp.mpf(2) ** 64
            pts.append((a, a if rng.random() < 0.5 else a + mp.mpf(2) ** rng.choice([-300, -250, -60])))
        for a, b in pts:
            X = cc.iv.mpf([a, b])
            G = cc.g_exp(X)
            checks += 1
            if not (mp.mpf(G.a) <= mp.exp(mp.mpf(X.a)) and mp.exp(mp.mpf(X.b)) <= mp.mpf(G.b)):
                misses += 1
                notes.append("g_exp misses on [%s, %s]" % (mp.nstr(a, 20), mp.nstr(b, 20)))
        PER = 2 * mp.pi / mp.log(2)

        def holds(ball, v):
            return abs(mp.mpf(ball[0]) / mp.mpf(2) ** F - v) <= mp.mpf(ball[2]) / mp.mpf(2) ** F

        for name, ok in [("IV_L", mp.mpf(cc.IV_L.a) <= mp.log(2) <= mp.mpf(cc.IV_L.b)),
                         ("IV_PI", mp.mpf(cc.IV_PI.a) <= mp.pi <= mp.mpf(cc.IV_PI.b)),
                         ("L_BALL", holds(cc.L_BALL, mp.log(2))), ("PER_BALL", holds(cc.PER_BALL, PER))] + [
                ("cut %d" % k, holds(cc.ycut_ball(k), (mp.mpf(2 * k + 1) / 2) * PER)) for k in range(-3, 3)]:
            checks += 1
            if not ok:
                misses += 1
                notes.append("%s does not hold its true value" % name)
        for J in (16, 32, 64):
            W = cc.roots_of_unity(J)
            for m in range(J):
                checks += 1
                c = mp.mpc(W[m][0], W[m][1]) / mp.mpf(2) ** F
                if abs(c - mp.expj(2 * mp.pi * m / J)) > mp.mpf(W[m][2]) / mp.mpf(2) ** F:
                    misses += 1
                    notes.append("root of unity %d of %d misses" % (m, J))
    return checks, misses, notes


def site_list(fn):
    """the candidate sites of the row's box, as u = -n + i k PER (n = 0 .. N0, k = -2 .. 2), in units (centre of k PER)"""
    return [(n, k, -n * ONE, k * cc.PER_BALL[0]) for n in range(fn.N0 + 1) for k in range(-2, 3)]


def inside(ball, ref_re, ref_im):
    """is the reference point (mpf) inside the ball? exact enough: compared at F + 200 bits"""
    with mp.workprec(F + 200):
        cx = mp.mpf(ball[0]) / mp.mpf(2) ** F
        cy = mp.mpf(ball[1]) / mp.mpf(2) ** F
        r = mp.mpf(ball[2]) / mp.mpf(2) ** F
        d = mp.sqrt((ref_re - cx) ** 2 + (ref_im - cy) ** 2)
        return bool(d <= r), d, r


def p_mp(fn):
    with mp.workdps(80):
        return mp.mpf(fn.p_frac.numerator) / fn.p_frac.denominator


def sample_point(rng, fn, X, Y, margin_site):
    """a random point of the row's box with 150 fractional bits, at least margin_site from every site"""
    xlo, xhi = X[0], X[-1]
    ylo, yhi = Y[0][0] - Y[0][2], Y[-1][0] + Y[-1][2]
    for _ in range(1000):
        ux = xlo + ((rng.getrandbits(150) * (xhi - xlo)) >> 150)
        uy = ylo + ((rng.getrandbits(150) * (yhi - ylo)) >> 150)
        ux = (ux >> (F - 150)) << (F - 150)
        uy = (uy >> (F - 150)) << (F - 150)
        if fn.nearest_site(ux, uy) > margin_site:
            return ux, uy
    raise RuntimeError("no sample point found")


# ----------------------------------------------------------------------------------------------------------- MP1: the tail battery
def tail_battery(ps, npts, seed=20261127, log=print):
    out = dict(checks=0, violations=0, invalid=0, worst_ratio=None, rows=[])
    for pk in ps:
        fn = cc.PhiFn(Fraction(pk))
        X, Y = cc.row_geometry(fn)
        rng = random.Random("%s/%s" % (seed, pk))
        pm = p_mp(fn)
        rowmin = None
        nchk = nv = 0
        for k in range(npts):
            ux, uy = sample_point(rng, fn, X, Y, ONE // 20)
            sre = to_mp(ux) + pm
            sim = to_mp(uy)
            sx = fn.px + ux
            R = (abs(sx) + abs(uy)) >> F
            nv0 = max(8, ((-ux) >> F) + 4, R + 4)
            for N in (nv0, nv0 + 16, nv0 + 48, nv0 + 96):
                # in-path form: the ball series at the point, truncated at N
                res = fn.series((ux, uy, 0), N=N)
                # standalone form: the box [ux - 2^-10, ux + 2^-10] x [uy - 2^-10, uy + 2^-10]
                h = 1 << (F - 10)
                try:
                    tb = cc.tail_bound_box_units(ux - h, ux + h, uy - h, uy + h, (fn.px, fn.pr), N)
                except cc.TailInvalid:
                    tb = None
                    out["invalid"] += 1
                true, _ = phi_ref(sre, sim, pm, 4 * N, dps=60, n_from=N + 1)
                ta = abs(true)
                for bound in (res.tau, tb):
                    if bound is None:
                        continue
                    b = to_mp(bound)
                    nchk += 1
                    if not (b >= ta):
                        nv += 1
                        log("TAIL VIOLATION p %s u (%s, %s) N %d bound %s true %s" % (pk, mp.nstr(to_mp(ux), 12), mp.nstr(to_mp(uy), 12), N,
                                                                                    mp.nstr(b, 5), mp.nstr(ta, 5)))
                    elif ta > 0:
                        ratio = b / ta
                        rowmin = ratio if rowmin is None else min(rowmin, ratio)
        out["checks"] += nchk
        out["violations"] += nv
        if rowmin is not None:
            out["worst_ratio"] = rowmin if out["worst_ratio"] is None else min(out["worst_ratio"], rowmin)
        out["rows"].append(dict(p=pk, checks=nchk, violations=nv, min_bound_over_true=None if rowmin is None else mp.nstr(rowmin, 4)))
    out["worst_ratio"] = None if out["worst_ratio"] is None else mp.nstr(out["worst_ratio"], 4)
    out["passed"] = (out["violations"] == 0 and out["checks"] > 0)
    return out


# ----------------------------------------------------------------------------------------------------------- MP2: the inclusion battery
def inclusion_battery(ps, npts, nballs, nmodels, seed=20261128, log=print, nnear=0, nbound=0):
    out = dict(checks=0, misses=0, rows=[])
    oc, om, onotes = outside_pieces(random.Random("%s/outside/%s" % (seed, ",".join(ps))))
    out["outside"] = dict(checks=oc, misses=om, notes=onotes[:10])
    out["checks"] += oc
    out["misses"] += om
    for nt in onotes[:10]:
        log("INCLUSION MISS outside pieces: %s" % nt)
    for pk in ps:
        fn = cc.PhiFn(Fraction(pk))
        X, Y = cc.row_geometry(fn)
        rng = random.Random("%s/%s" % (seed, pk))
        pm = p_mp(fn)
        nchk = nmiss = 0
        worst = None
        missed = []

        def check(ball, ref, what):
            nonlocal nchk, nmiss, worst
            ok, d, r = inside(ball, ref.real, ref.imag)
            nchk += 1
            if not ok:
                nmiss += 1
                if len(missed) < 5:
                    missed.append("%s: distance %s radius %s" % (what, mp.nstr(d, 5), mp.nstr(r, 5)))
                log("INCLUSION MISS p %s %s: distance %s radius %s" % (pk, what, mp.nstr(d, 5), mp.nstr(r, 5)))
            elif r > 0:
                q = d / r
                worst = q if worst is None else max(worst, q)

        # points, with the two tail targets the certified paths use
        for k in range(npts):
            ux, uy = sample_point(rng, fn, X, Y, ONE // 20)
            ref_f, ref_g = phi_ref(to_mp(ux) + pm, to_mp(uy), pm, 400)
            for tt in (1 << (F - 64), 1 << (F - 140)):
                fb, gb = cc.enclose(fn, (ux, uy, 0), tt)
                check(fb, ref_f, "Phi at a point")
                check(gb, ref_g, "Phi' at a point")
            # the Krawczyk path's own enclosures: Phi at the centre, Phi' over the disc D(m, w15) round a square of half-width w
            check(cc.value_at(fn, ux, uy, 1 << (F - 140)), ref_f, "Krawczyk value at the centre")
            for lgw in (20, 64):
                w = 1 << (F - lgw)
                gk, w15 = cc.deriv_over_square(fn, ux, uy, w, 1 << (F - 140))
                check(gk, ref_g, "Krawczyk derivative (w = 2^-%d) at the centre" % lgw)
                if lgw == 20:
                    for t in range(2):
                        ox = ((rng.getrandbits(40) - (1 << 39)) * w) >> 39
                        oy = ((rng.getrandbits(40) - (1 << 39)) * w) >> 39
                        ox = (ox >> (F - 150)) << (F - 150)
                        oy = (oy >> (F - 150)) << (F - 150)
                        _, rg2 = phi_ref(to_mp(ux + ox) + pm, to_mp(uy + oy), pm, 400)
                        check(gk, rg2, "Krawczyk derivative (w = 2^-20) inside the square")
        # small balls: the reference at the centre and at two points inside
        for k in range(nballs):
            ux, uy = sample_point(rng, fn, X, Y, ONE // 10)
            for lg in (10, 27):
                r = 1 << (F - lg)
                fb, gb = cc.enclose(fn, (ux, uy, r), 1 << (F - 64))
                for t in range(3):
                    if t == 0:
                        ox = oy = 0
                    else:
                        while True:
                            ox = rng.getrandbits(40) - (1 << 39)
                            oy = rng.getrandbits(40) - (1 << 39)
                            if ox * ox + oy * oy <= (1 << 78):
                                break
                        ox = (ox * r) >> 39
                        oy = (oy * r) >> 39
                        ox = (ox >> (F - 150)) << (F - 150)
                        oy = (oy >> (F - 150)) << (F - 150)
                    ref_f, ref_g = phi_ref(to_mp(ux + ox) + pm, to_mp(uy + oy), pm, 400)
                    check(fb, ref_f, "Phi on a ball of radius 2^-%d" % lg)
                    check(gb, ref_g, "Phi' on a ball of radius 2^-%d" % lg)
        # patch models on random grid edges: P(t) + E and the piece enclosures against the reference on the edge
        cfg = cc.Cfg()
        st = cc.Stats()
        for k in range(nmodels):
            vertical = rng.random() < 0.7
            if vertical:
                i = rng.randrange(len(X))
                j = rng.randrange(len(Y) - 1)
                a, b = Y[j][0], Y[j + 1][0]
                c = a + ((rng.getrandbits(60) * (b - a)) >> 60)
                c = (c >> (F - 150)) << (F - 150)
                mx, my = X[i], c
            else:
                j = rng.randrange(len(Y))
                i = rng.randrange(len(X) - 1)
                a, b = X[i], X[i + 1]
                c = a + ((rng.getrandbits(60) * (b - a)) >> 60)
                c = (c >> (F - 150)) << (F - 150)
                mx, my = c, Y[j][0]
                my = (my >> (F - 150)) << (F - 150)
            rho = cc._choose_rho(fn, mx, my, cfg)
            r_u = (rho * 2) // 5
            r_u = (r_u >> (F - 150)) << (F - 150)
            try:
                model = cc.build_model(fn, mx, my, r_u, rho, cfg, st)
            except cc.SiteError:
                continue
            for t in range(4):
                tt = rng.getrandbits(40) - (1 << 39)          # t in [-1, 1) on the edge direction, 39 fractional bits
                tu = (tt << F) >> 39
                if vertical:
                    hx, hy = 0, (r_u * tu) >> F
                    tball = (0, tu, 0)
                else:
                    hx, hy = (r_u * tu) >> F, 0
                    tball = (tu, 0, 0)
                hx = (hx >> (F - 150)) << (F - 150)
                hy = (hy >> (F - 150)) << (F - 150)
                # the exact t of the rounded point
                tx = (hx << F) // r_u
                ty = (hy << F) // r_u
                pc = cc.horner(model["coeffs"], (tx, ty, 4), cc.cb_mul)
                enc = (pc[0], pc[1], pc[2] + model["E"])
                ref_f, _ = phi_ref(to_mp(mx + hx) + pm, to_mp(my + hy), pm, 400)
                check(enc, ref_f, "patch model P(t) + E (J %d, N %d)" % (model["J"], model["N"]))
                # a sub-piece around the point
                half = 1 << (F - 8)
                tcx, tcy = tx, ty
                penc = cc.piece_enclosure(model, (tcx, tcy, 4), half)
                for t2 in range(2):
                    off = ((rng.getrandbits(30) - (1 << 29)) * half) >> 29
                    off = ((off * r_u) >> F)
                    off = (off >> (F - 150)) << (F - 150)
                    qx, qy = (hx, hy + off) if vertical else (hx + off, hy)
                    if abs(off) > ((half * r_u) >> F):
                        continue
                    ref2, _ = phi_ref(to_mp(mx + qx) + pm, to_mp(my + qy), pm, 400)
                    check(penc, ref2, "piece enclosure")
        # FIX 1 (T5): points 2^-4 to 2^-70 from a site, where the reciprocal's radius is most of the enclosure (reference phi_ref_hp)
        sites = site_list(fn)

        def direction(length):
            """a random exact offset of length at most `length` units (floored), from a random Gaussian integer"""
            while True:
                dx = rng.getrandbits(40) - (1 << 39)
                dy = rng.getrandbits(40) - (1 << 39)
                ln = cc.isqrt(dx * dx + dy * dy)
                if ln > (1 << 30):
                    return (dx * length) // (ln + 1), (dy * length) // (ln + 1)

        for k in range(nnear):
            n_s, k_s, sx_u, sy_u = sites[rng.randrange(len(sites))]
            e = rng.choice([4, 10, 24, 40, 70])
            ox, oy = direction(ONE >> e)
            ux, uy = sx_u + ox, sy_u + oy
            rf, rg = phi_ref_hp(to_mp(ux), to_mp(uy), fn.p_frac, 400)
            what = "near the site n %d k %d at about 2^-%d" % (n_s, k_s, e)
            check(cc.value_at(fn, ux, uy, 1 << (F - 140)), rf, "Krawczyk value " + what)
            fb, gb = cc.enclose(fn, (ux, uy, 0), 1 << (F - 64))
            check(fb, rf, "Phi at a point " + what)
            check(gb, rg, "Phi' at a point " + what)
        # FIX 1 (T5): balls of radius 2^-40 to 1/8 (the big-disc path of 2^u), centred 2r to 3r from a site, with the reference at the
        # centre and at four points on the boundary circle (shrunk by 2^-60, so inside the closed ball)
        for k in range(nbound):
            n_s, k_s, sx_u, sy_u = sites[rng.randrange(len(sites))]
            lgr = rng.choice([40, 12, 5, 3])
            r = ONE >> lgr
            dist = 2 * r + ((rng.getrandbits(30) * r) >> 30)
            ox, oy = direction(dist)
            ux, uy = sx_u + ox, sy_u + oy
            try:
                fb, gb = cc.enclose(fn, (ux, uy, r), 1 << (F - 64))
            except (cc.SiteError, cc.TailInvalid) as ex:
                log("inclusion p %s: a boundary ball was refused (%s); not counted" % (pk, ex))
                continue
            bx, by = direction(r)
            bx -= bx >> 60
            by -= by >> 60
            what = "on a ball of radius 2^-%d, %s from the site n %d k %d" % (lgr, "2r to 3r", n_s, k_s)
            for qx, qy in ((0, 0), (bx, by), (-by, bx), (-bx, -by), (by, -bx)):
                rf, rg = phi_ref_hp(to_mp(ux + qx), to_mp(uy + qy), fn.p_frac, 400)
                check(fb, rf, "Phi " + what + (" (centre)" if qx == qy == 0 else " (boundary)"))
                check(gb, rg, "Phi' " + what + (" (centre)" if qx == qy == 0 else " (boundary)"))
        out["checks"] += nchk
        out["misses"] += nmiss
        out["rows"].append(dict(p=pk, checks=nchk, misses=nmiss, worst_distance_over_radius=None if worst is None else mp.nstr(worst, 4),
                                first_misses=missed))
        log("inclusion p %s: %d checks, %d misses" % (pk, nchk, nmiss))
    out["passed"] = (out["misses"] == 0 and out["checks"] > 0)
    return out


# ----------------------------------------------------------------------------------------------------------- MP3: known answers
def exact_cut(q):
    return (cc.frac_units(Fraction(q))[0], 0, 0)


def known_answers(log=print):
    res = []
    present = lambda site: ("present", "known by construction")
    per_half = [cc.ycut_ball(k) for k in (-1, 0, 1)]   # -PER/2, PER/2, 3PER/2

    def run(name, fn, X, Y, sites, zeros, expect_counts, pole_fn=present):
        t0 = time.time()
        zu = [(cc.frac_units(Fraction(a))[0], cc.frac_units(Fraction(b))[0]) for a, b in zeros]
        r, tm = cc.certify_grid(fn, X, Y, lambda i, j: sites.get((i, j)), pole_fn, zu)
        counts = [c["count"] for c in r["cells"]]
        ok = (r["certified"] and counts == expect_counts and r["n_zero_boxes"] == len(zeros))
        res.append(dict(name=name, passed=ok, counts=counts, expected=expect_counts, certified=r["certified"], reasons=r["reasons"],
                        boxes=r["n_zero_boxes"], box_winding=r["box_winding"], seconds=round(time.time() - t0, 1)))
        log("known %s: counts %s expected %s certified %s boxes %d -> %s" % (name, counts, expect_counts, r["certified"], r["n_zero_boxes"],
                                                                         "PASS" if ok else "FAIL"))

    # KA1: three simple zeros and the poles u = 2 pi i k / L of 1/(2^u - 1); cell (0,0) holds the zeros and the pole 0, cell (0,1) the pole i PER
    f1 = cc.TestFn("KA1", zeros=[("1/4", "1"), ("-1/5", "-5/2"), ("1/10", "1/20")], poles_c=["0"])
    run("KA1 three zeros, one pole per cell", f1, [exact_cut("-1/2")[0], exact_cut("1/2")[0]], per_half, {(0, 0): "u=0", (0, 1): "u=i PER"},
        [("0.250001", "1.000002"), ("-0.2", "-2.5"), ("0.1", "0.05")], [3, 0])
    # KA2: one term of Phi, Q_6(s) rho_6(u) at p = 5/2: zeros at s = 0, -1, -2, -3, (-33 -/+ sqrt 505)/2, the pole u = -6 present
    f2 = cc.TestFn("KA2", term=(6, "5/2"))
    phi25 = cc.PhiFn(Fraction(5, 2))
    run("KA2 one term of Phi (n = 6, p = 5/2)", f2, [exact_cut("-17/2")[0], exact_cut("-13/2")[0], exact_cut("-3")[0], exact_cut("-2")[0]],
        [per_half[0], per_half[1]], {(1, 0): (6, 0)},
        [("-7.7639", "0.000001"), ("-3.5", "0"), ("-4.5", "0"), ("-5.5", "0"), ("-2.5", "0")], [1, 3, 1],
        pole_fn=lambda site: cc.pole_status(phi25, site[0], site[1]))
    # KA3: 2^u - 2^(3/10), zeros u = 3/10 + i k PER, no poles
    f3 = cc.TestFn("KA3", expo="3/10")
    run("KA3 an exponential, two zeros", f3, [exact_cut("-1/5")[0], exact_cut("4/5")[0]], per_half, {},
        [("0.3", "0"), ("0.3", "9.0647202836543876192553658914333")], [1, 1])
    # KA4: the three parts at once: (u - z) (2^u - 2^(1/2)) / (2^(u - 1/4) - 1), a zero, an exponential's zero and a pole in one cell
    f4 = cc.TestFn("KA4", zeros=[("-3/10", "2")], poles_c=["1/4"], expo="1/2")
    run("KA4 a zero, an exponential zero and a pole together", f4, [exact_cut("-1")[0], exact_cut("1")[0]], [per_half[0], per_half[1]],
        {(0, 0): "u=1/4"}, [("-0.3", "2"), ("0.5", "0")], [2])
    # KA5 (FIX 1, T4): (1 + i) u on the square [-1, 1] x [-1, 1]. Its corners go to 2, 2i, -2 and -2i, on the axes, and each edge stays in
    # one quadrant, so every quadrant change happens at a corner: the winding 1 comes from the four corner steps of loop_winding alone
    f5 = Turned("KA5", 1, 1, cc.TestFn("one zero at 0", zeros=[("0", "0")]))
    run("KA5 every quadrant change at a corner (the corner steps carry the whole winding)", f5, [exact_cut("-1")[0], exact_cut("1")[0]],
        [exact_cut("-1"), exact_cut("1")], {}, [("0.0000001", "-0.0000001")], [1])
    return dict(tests=res, passed=all(t["passed"] for t in res))


class Turned(object):
    """c g(u): a test function g turned and scaled by an exact complex constant c (FIX 1, T4); the same zeros and poles as g"""

    def __init__(self, name, c_re, c_im, base):
        self.name = name
        self.base = base
        self.c = (cc.frac_units(Fraction(c_re))[0], cc.frac_units(Fraction(c_im))[0], 0)

    def nearest_site(self, mx, my):
        return self.base.nearest_site(mx, my)

    def series(self, u, N=None, tau_target=None, deriv=False):
        r = self.base.series(u, N=N, tau_target=tau_target, deriv=deriv)
        return cc.Result(cc.cb_mul(self.c, r.F), cc.cb_mul(self.c, r.G) if deriv else None, 0, 0)


# ----------------------------------------------------------------------------------------------------------- MP3: the negatives
def negatives(log=print):
    res = []
    cfg = cc.Cfg()

    def add(name, ok, detail):
        res.append(dict(name=name, passed=bool(ok), detail=detail))
        log("negative %s -> %s (%s)" % (name, "PASS" if ok else "FAIL", detail))

    g = cc.TestFn("one zero at 1/4", zeros=[("1/4", "0")])
    e = cc.certify_edge(g, "h", 0, cc.frac_units(Fraction(-1))[0], cc.frac_units(Fraction(1))[0], 0, cfg)
    add("an edge along y = 0 through the zero 1/4 refuses", not e["ok"], e.get("reason", "counted"))
    e = cc.certify_edge(g, "v", cc.frac_units(Fraction(1, 4))[0], -ONE, ONE, 0, cfg)
    add("an edge along x = 1/4 through the zero 1/4 refuses", not e["ok"], e.get("reason", "counted"))
    # Phi itself: row p = 3 has a real zero near s = -12.3147 (u near -15.3147); the edge Im u = 0 from u = -15.5 to -14.5 runs through it
    phi3 = cc.PhiFn(Fraction(3))
    e = cc.certify_edge(phi3, "h", 0, (-31) << (F - 1), (-29) << (F - 1), 0, cfg)
    add("Phi, p = 3: an edge along the real axis through its real zero refuses", not e["ok"], e.get("reason", "counted"))
    # a grid whose row cut runs through a zero is not certified
    gz = cc.TestFn("zero on a cut", zeros=[("1/4", "1")])
    r, _ = cc.certify_grid(gz, [-ONE, ONE], [exact_cut("-2"), exact_cut("1"), exact_cut("3")], lambda i, j: None,
                           lambda s: ("none", ""), [(cc.frac_units(Fraction(1, 4))[0], ONE)])
    add("a cell boundary through a zero: the grid is not certified", (not r["certified"]) and any("refused" in x for x in r["reasons"]),
        "; ".join(r["reasons"])[:300])
    # Krawczyk around no zero
    phim = cc.PhiFn(Fraction(-61, 20))
    ok, info = cc.krawczyk_box(phim, ONE, ONE, 1 << (F - 20), cfg.tau_kraw)
    add("Phi, p = -3.05: a box at u = 1 + i (no zero) fails", not ok, str(info))
    f1 = cc.TestFn("KA1", zeros=[("1/4", "1"), ("-1/5", "-5/2"), ("1/10", "1/20")], poles_c=["0"])
    ok, info = cc.krawczyk_box(f1, cc.frac_units(Fraction(2, 5))[0], cc.frac_units(Fraction(-2, 5))[0], 1 << (F - 10), cfg.tau_kraw)
    add("KA1: a box at 0.4 - 0.4i (no zero) fails", not ok, str(info))
    # two zeros 1/1000 apart in one box
    g2 = cc.TestFn("two close zeros", zeros=[("301/1000", "1/5"), ("3/10", "1/5")])
    ok, info = cc.krawczyk_box(g2, cc.frac_units(Fraction(601, 2000))[0], cc.frac_units(Fraction(1, 5))[0], 1 << (F - 6), cfg.tau_kraw)
    add("a box holding two zeros 1/1000 apart, centred at their midpoint, fails", not ok, str(info))
    ok, info = cc.krawczyk_box(g2, cc.frac_units(Fraction(751, 2500))[0], cc.frac_units(Fraction(1, 5))[0], 1 << (F - 6), cfg.tau_kraw)
    add("a box holding two zeros 1/1000 apart, centred off their midpoint (f' not 0 there), fails", not ok, str(info))
    ok1, info1 = cc.krawczyk_box(g2, cc.frac_units(Fraction(3, 10))[0], cc.frac_units(Fraction(1, 5))[0], 1 << (F - 14), cfg.tau_kraw)
    add("control: a box of half-width 2^-14 round one of them succeeds", ok1, str(info1))
    g3 = cc.TestFn("double zero", zeros=[("3/10", "1/5"), ("3/10", "1/5")])
    ok, info = cc.krawczyk_box(g3, cc.frac_units(Fraction(3, 10))[0], cc.frac_units(Fraction(1, 5))[0], 1 << (F - 12), cfg.tau_kraw)
    add("a box centred on a double zero fails", not ok, str(info))
    ok, info = cc.krawczyk_box(g3, cc.frac_units(Fraction(30001, 100000))[0], cc.frac_units(Fraction(1, 5))[0], 1 << (F - 12), cfg.tau_kraw)
    add("a box holding a double zero, centred 1/100000 off it, fails", not ok, str(info))
    # FIX 1 (m6): at a half-width of 1 unit, 3w - w15 is 0; the box must refuse by name, not raise ZeroDivisionError
    try:
        ok, info = cc.krawczyk_box(phim, ONE, ONE, 1, cfg.tau_kraw)
        add("a Krawczyk box of half-width 1 unit refuses without an exception", (not ok) and "3w - w15" in info.get("error", ""), str(info))
    except Exception as ex:
        add("a Krawczyk box of half-width 1 unit refuses without an exception", False, "raised %r" % ex)

    # FIX 1 (m7): Y = 0 (a derivative over 2^256, so 1/G floors to 0) is refused by name
    class HugeSlope(object):
        def series(self, u, N=None, tau_target=None, deriv=False):
            return cc.Result((ONE, 0, 0), (1 << 600, 0, 0) if deriv else None, 0, 0)

    ok, info = cc.krawczyk_box(HugeSlope(), 0, 0, 1 << (F - 20), cfg.tau_kraw)
    add("a Krawczyk box whose Y is 0 is refused (the proof needs Y nonzero)", (not ok) and "Y = 0" in info.get("error", ""), str(info))
    # a cell with two zeros, one left out of the list: not certified
    f3 = cc.TestFn("KA3", expo="3/10")
    per_half = [cc.ycut_ball(k) for k in (-1, 0, 1)]
    r, _ = cc.certify_grid(f3, [cc.frac_units(Fraction(-1, 5))[0], cc.frac_units(Fraction(4, 5))[0]], [per_half[0], per_half[2]],
                           lambda i, j: None, lambda s: ("none", ""), [(cc.frac_units(Fraction(3, 10))[0], 0)])
    add("a cell holding two zeros with one listed is not certified", (not r["certified"]) and any("proven boxes 1, certified count 2" in x
                                                                                                    for x in r["reasons"]), "; ".join(r["reasons"])[:300])
    # an undecided pole leaves its cell not certified
    r, _ = cc.certify_grid(f1, [cc.frac_units(Fraction(-1, 2))[0], cc.frac_units(Fraction(1, 2))[0]], [per_half[0], per_half[1]],
                           lambda i, j: "u=0", lambda s: ("undecided", "forced"),
                           [(cc.frac_units(Fraction(a))[0], cc.frac_units(Fraction(b))[0]) for a, b in (("1/4", "1"), ("-1/5", "-5/2"), ("1/10", "1/20"))])
    add("an undecided pole leaves its cell not certified", not r["certified"], "; ".join(r["reasons"])[:300])
    return dict(tests=res, passed=all(t["passed"] for t in res))


# ----------------------------------------------------------------------------------------------------------- main
def versions():
    """the sha256 of the code this process runs: the core's loaded bytes; this file's loaded bytes inside the driver (LOADED_SHA256,
    set by the driver before these lines ran), or this file read from disk when it runs on its own"""
    tests_sha = globals().get("LOADED_SHA256") or cc.sha256_file(os.path.join(HERE, "cert1_tests_2026-11-27.py"))
    return dict(core_sha256=cc.LOADED_SHA256, tests_sha256=tests_sha, core_version=cc.CORE_VERSION,
                python=sys.version.split()[0], mpmath=mp.__version__, backend=mp.libmp.BACKEND)


# FIX 1 (T5): incl_near points 2^-4 to 2^-70 from a site, incl_bound balls of radius 2^-40 to 1/8 with references on their boundary
SIZES = dict(small=dict(tail=3, incl_pts=2, incl_balls=1, incl_models=2, incl_near=3, incl_bound=3),
             large=dict(tail=8, incl_pts=5, incl_balls=3, incl_models=6, incl_near=8, incl_bound=6))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--battery", default="all")
    ap.add_argument("--size", default="small")
    ap.add_argument("--rows", default="all")
    ap.add_argument("--out", default=None)
    a = ap.parse_args()
    sz = SIZES[a.size]
    ps = row_ps() if a.rows == "all" else [repr(float(x)) for x in a.rows.split(",")]
    t0 = time.time()
    out = dict(versions=versions(), size=a.size, started=time.strftime("%Y-%m-%d %H:%M:%S"))
    if a.battery in ("tail", "all"):
        out["tail"] = tail_battery(ps, sz["tail"])
        print("TAIL: %d checks, %d violations, %d box bounds not valid there, smallest bound/true %s -> %s" % (
            out["tail"]["checks"], out["tail"]["violations"], out["tail"]["invalid"], out["tail"]["worst_ratio"],
            "PASS" if out["tail"]["passed"] else "FAIL"), flush=True)
    if a.battery in ("inclusion", "all"):
        out["inclusion"] = inclusion_battery(ps, sz["incl_pts"], sz["incl_balls"], sz["incl_models"], log=lambda m: None,
                                             nnear=sz["incl_near"], nbound=sz["incl_bound"])
        print("INCLUSION: %d checks, %d misses -> %s" % (out["inclusion"]["checks"], out["inclusion"]["misses"],
                                                         "PASS" if out["inclusion"]["passed"] else "FAIL"), flush=True)
    if a.battery in ("known", "all"):
        out["known"] = known_answers()
        print("KNOWN ANSWERS -> %s" % ("PASS" if out["known"]["passed"] else "FAIL"), flush=True)
    if a.battery in ("negatives", "all"):
        out["negatives"] = negatives()
        print("NEGATIVES -> %s" % ("PASS" if out["negatives"]["passed"] else "FAIL"), flush=True)
    parts = [k for k in ("tail", "inclusion", "known", "negatives") if k in out]
    out["passed"] = all(out[k]["passed"] for k in parts)
    out["seconds"] = round(time.time() - t0, 1)
    out["finished"] = time.strftime("%Y-%m-%d %H:%M:%S")
    print("BATTERY %s (%s, %s): %s in %.1f s" % (a.battery, a.size, ",".join(parts), "PASSED" if out["passed"] else "FAILED", out["seconds"]))
    if a.out:
        json.dump(out, open(a.out, "w", encoding="utf-8"), indent=1, sort_keys=True)
    sys.exit(0 if out["passed"] else 1)


if __name__ == "__main__":
    main()
