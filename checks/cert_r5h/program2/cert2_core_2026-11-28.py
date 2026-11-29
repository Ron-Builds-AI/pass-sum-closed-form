"""Step 4 of the certified path (job cert2): a second, independent certification of the zeros of Phi.

Builder: claude-fable-5-2. Library: python-flint 0.9.0 (Arb ball arithmetic in FLINT). Written from the
math and the criteria words only; no file of the first tool (cert1) was opened, imported or copied.
This file never opens the first tool's folder.

What is here, each part this builder's own:
  - Phi and Phi' as Arb balls and as Arb power series (the Taylor coefficients at a point);
  - the tail bound for the terms past N over a region (derivation in the build record, section 3);
  - a piece model on an edge: Taylor polynomial at the patch centre plus a Cauchy remainder plus the tail;
  - the change of argument along an edge, from pieces whose enclosure sits in a sector under 60 degrees;
  - winding numbers of cells, pole sites, the argument principle count;
  - Krawczyk squares for the zeros, Newton and a search for starting points (neither is a proof step).

Units: u = s - p. A zero square's centre is a pair of whole numbers in units of 2^-GRID_BITS.
"""
import math
from fractions import Fraction

from flint import acb, acb_series, arb, ctx, fmpq

VERSION = "s4_core_2026-11-28 v4 (fix 1)"
PREC = 256
GRID_BITS = 200
DEGREES = (12, 16, 20, 24, 32, 40, 48, 64)
PER_FLOAT = 2.0 * math.pi / math.log(2.0)


def setup(prec=PREC):
    ctx.prec = prec
    ctx.cap = max(DEGREES) + 2


class Refuse(Exception):
    """An edge, a cell or a region that cannot be certified; the reason is the text."""


def arb_fr(x):
    """An Arb ball holding the exact rational x (a Fraction, an int, or an fmpq)."""
    if isinstance(x, Fraction):
        return arb(fmpq(x.numerator, x.denominator))
    return arb(x)


def up_float(a):
    """A Python float that is certainly >= the arb a (a finite, nonnegative bound)."""
    f = float(a.upper())
    f = math.nextafter(f, math.inf)
    if not (arb(f) >= a):
        f = math.nextafter(f * (1.0 + 1e-12) + 1e-300, math.inf)
        if not (arb(f) >= a):
            raise Refuse("could not round a bound upward")
    return f


def square(m, half):
    """The closed square of centre m (acb) and half-width half (float), as an acb."""
    return acb(m.real + arb(0, half), m.imag + arb(0, half))


def per_ball():
    return 2 * arb.pi() / arb.const_log2()


# ---------------------------------------------------------------------------------------------------
# The functions. Each offers:
#   wide(S, target)   -> (ball of the main part over the acb S, tail bound arb, N) or None
#   point(u, N, tau)  -> ball of f at the (thin) acb u, tail included
#   taylor(m, d, N)   -> the first d Taylor coefficients of the main part at the exact point m
#   value_deriv(X)    -> (ball of f over X, ball of f' over X), tails included, or None
#   site_dist(x, y)   -> float distance to the nearest point where f may fail to be analytic (a guide only)
# ---------------------------------------------------------------------------------------------------

class PhiFn:
    """Phi for one row. p is an exact rational (Fraction)."""

    def __init__(self, p):
        self.pq = Fraction(p)
        self.p = arb_fr(self.pq)
        self.L = arb.const_log2()
        self.name = "Phi(p=%s)" % self.pq

    def site_dist(self, x, y):
        n = max(0, round(-x))
        k = round(y / PER_FLOAT)
        return math.hypot(x + n, y - k * PER_FLOAT)

    # -- the tail ------------------------------------------------------------------------------------
    def _tau(self, N, xmin, R, a_m1, a_0, a_p1):
        """tau >= |sum over n > N of Q_n rho_n| on a region with Re u >= xmin, |s| <= R and
        sup |A_(N-1)|, |A_N|, |A_(N+1)| <= the three given bounds. None when a condition fails."""
        delta = arb(N + 1) + xmin
        if not (delta >= 1):
            return None
        g = arb(1).max((arb(N + 1) + R) / (N + 2))
        if not (2 - g > 0):
            return None
        astar = a_m1.max(a_0).max(a_p1)
        tau = 12 * astar / ((arb(2) ** delta - 1) * (2 - g))
        if not tau.is_finite():
            return None
        return tau.upper()

    def choose_N(self, S, target, n_min=8, n_max=4000):
        """The first N (a multiple of 4, >= n_min) whose tail bound over S is <= target; (N, tau) or None."""
        s = S + self.p
        xmin = S.real.lower()
        R = s.abs_upper()
        a_prev = acb(0)
        a = acb(1)
        n = 0
        while n <= n_max:
            a_next = a * (s + n) / (n + 1)
            if n >= n_min and n % 4 == 0:
                tau = self._tau(n, xmin, R, a_prev.abs_upper(), a.abs_upper(), a_next.abs_upper())
                if tau is not None and tau <= target:
                    return n, tau
            a_prev, a = a, a_next
            n += 1
        return None

    def tail_over(self, S, N):
        """The tail bound over S for a given N, or None."""
        s = S + self.p
        xmin = S.real.lower()
        R = s.abs_upper()
        a_prev = acb(0)
        a = acb(1)
        for n in range(N):
            a_prev, a = a, a * (s + n) / (n + 1)
        a_next = a * (s + N) / (N + 1)
        return self._tau(N, xmin, R, a_prev.abs_upper(), a.abs_upper(), a_next.abs_upper())

    # -- the main part, terms 0..N; x is an acb or an acb_series ---------------------------------------
    def main(self, x, N):
        s = x + self.p
        E = (x * self.L).exp()
        a2 = 0
        a1 = 0
        a = 1
        tot = 0
        for n in range(N + 1):
            q = a + 4 * a1 + a2
            tot = tot + q / (E - 1)
            a2, a1 = a1, a
            a = a * (s + n) / (n + 1)
            E = E * 2
        return tot

    def wide(self, S, target):
        got = self.choose_N(S, target)
        if got is None:
            return None
        N, tau = got
        val = self.main(S, N)
        if not val.is_finite():
            return None
        return val, tau, N

    def point(self, u, N=None, tau=None):
        if N is None:
            got = self.choose_N(u, arb(2) ** (-120))
            if got is None:
                raise Refuse("tail conditions fail at a point")
            N, tau = got
        val = self.main(u, N)
        if not val.is_finite():
            raise Refuse("Phi is not finite at a point (a site)")
        t = arb(0, up_float(tau))
        return val + acb(t, t)

    def taylor(self, m, d, N):
        old = ctx.cap
        ctx.cap = d
        try:
            x = acb_series([m, 1], d)
            ser = self.main(x, N)
            co = ser.coeffs()
        finally:
            ctx.cap = old
        co = list(co) + [acb(0)] * (d - len(co))
        return co[:d]

    def value_deriv(self, X, target=None):
        """Phi and Phi' over the acb X (a point or a small square), tails included; None if not finite."""
        if target is None:
            target = arb(2) ** (-150)
        dd = 0.125
        Xp = acb(X.real + arb(0, dd), X.imag + arb(0, dd))
        got = self.choose_N(Xp, target)
        if got is None:
            return None
        N, tau_p = got
        old = ctx.cap
        ctx.cap = 2
        try:
            ser = self.main(acb_series([X, 1], 2), N)
            co = list(ser.coeffs()) + [acb(0), acb(0)]
        finally:
            ctx.cap = old
        f, df = co[0], co[1]
        if not (f.is_finite() and df.is_finite()):
            return None
        # the tail over X is at most its bound over the bigger square Xp; its derivative on X is at most
        # tau(Xp)/dd by Cauchy's estimate (every point of X is the centre of a disc of radius dd inside Xp,
        # and the tail is analytic on Xp because delta >= 1 there).
        t0 = arb(0, up_float(tau_p))
        t1 = arb(0, up_float(tau_p / dd))
        return f + acb(t0, t0), df + acb(t1, t1), N


class GenFn:
    """A test function built from a formula in +, -, *, / and exp, with no tail. func(x) must accept an
    acb or an acb_series. sites: list of (x, y) floats where it may have poles (a guide only)."""

    def __init__(self, func, sites=(), name="test"):
        self.func = func
        self.sites = list(sites)
        self.name = name

    def site_dist(self, x, y):
        if not self.sites:
            return 1e9
        return min(math.hypot(x - a, y - b) for a, b in self.sites)

    def wide(self, S, target):
        val = self.func(S)
        if not val.is_finite():
            return None
        return val, arb(0), None

    def point(self, u, N=None, tau=None):
        val = self.func(u)
        if not val.is_finite():
            raise Refuse("the function is not finite at a point")
        return val

    def taylor(self, m, d, N):
        old = ctx.cap
        ctx.cap = d
        try:
            ser = self.func(acb_series([m, 1], d))
            co = list(ser.coeffs())
        finally:
            ctx.cap = old
        co = co + [acb(0)] * (d - len(co))
        return co[:d]

    def value_deriv(self, X, target=None):
        old = ctx.cap
        ctx.cap = 2
        try:
            ser = self.func(acb_series([X, 1], 2))
            co = list(ser.coeffs()) + [acb(0), acb(0)]
        finally:
            ctx.cap = old
        if not (co[0].is_finite() and co[1].is_finite()):
            return None
        return co[0], co[1], None


# ---------------------------------------------------------------------------------------------------
# The piece model and the change of argument along an edge
# ---------------------------------------------------------------------------------------------------

class Layout:
    def __init__(self, q=0.4, rho_max=1.0, n0=4, site_frac=0.55, max_depth=44, piece_depth=44,
                 tail_target_bits=90, plant=None):
        self.q = q
        self.rho_max = rho_max
        self.n0 = n0
        self.site_frac = site_frac
        self.max_depth = max_depth
        self.piece_depth = piece_depth
        self.tail_target_bits = tail_target_bits
        self.plant = plant          # None, or "no_remainder" (a planted fault, tests only)


CELL_LAYOUT = dict(q=0.4, rho_max=1.0, n0=4)
BOX_LAYOUT = dict(q=0.3, rho_max=0.7, n0=6)


def new_stats():
    return {"patches": 0, "pieces": 0, "point_evals": 0, "taylors": 0, "max_N": 0, "max_patch_depth": 0,
            "max_piece_depth": 0, "deg_hist": {}}


class Patch:
    """The model of f on the part of an edge within r of the exact centre m:
    f(m + h) lies in P(h) + D(0, err) for every |h| <= r."""

    def __init__(self, m, r, coeffs, err, N, tau, S):
        self.m = m
        self.r = r
        self.coeffs = coeffs
        self.dcoeffs = [k * coeffs[k] for k in range(1, len(coeffs))]
        self.err = err
        self.errbox = acb(arb(0, err), arb(0, err))
        self.N = N
        self.tau = tau
        self.S = S

    def enclose(self, H):
        """A ball holding f(m + h) for every h in the acb rectangle H (which must lie within |h| <= r)."""
        if not (H.abs_upper() <= self.r):
            raise Refuse("internal: a piece reaches outside its patch")
        hc = acb(H.real.mid(), H.imag.mid())
        val = acb(0)
        for c in reversed(self.coeffs):
            val = val * hc + c
        dv = acb(0)
        for c in reversed(self.dcoeffs):
            dv = dv * H + c
        # mean value form: P(h) - P(hc) = (h - hc) * (an average of P' over the segment, inside hull P'(H))
        return val + dv * (H - hc) + self.errbox


def build_patch(fn, m, r_arb, rho_f, lay, stats):
    """Build the model on the square S = m + [-rho, rho]^2 for pieces within r of m.
    Returns a Patch, or a string naming why not: 'wide' (S is not usable), 'zero' (f(m) may be 0),
    'degree' (no degree is enough at this ratio)."""
    S = square(m, rho_f)
    target = arb(2) ** (-lay.tail_target_bits)
    got = fn.wide(S, target)
    if got is None:
        return "wide"
    val, tau, N = got
    M = val.abs_upper()
    wm = fn.point(m, N, tau)
    stats["point_evals"] += 1
    lo = wm.abs_lower()
    if not (lo > 0):
        return "zero"
    if not (tau <= lo / (1 << 30)):
        got = fn.wide(S, lo / (1 << 40))
        if got is None:
            return "wide"
        val, tau, N = got
        M = val.abs_upper()
        if not (tau <= lo / (1 << 30)):
            return "wide"
    q = r_arb / arb(rho_f)
    if not (q < 0.75):
        return "degree"
    deg = None
    for d in DEGREES:
        rem = M * q ** d / (1 - q)
        if rem <= lo / 16:
            deg = d
            break
    if deg is None:
        return "degree"
    coeffs = fn.taylor(m, deg, N)
    stats["taylors"] += 1
    if not all(c.is_finite() for c in coeffs):
        return "wide"
    if lay.plant == "no_remainder":
        rem = arb(0)
    err = up_float(rem + tau)
    stats["patches"] += 1
    stats["deg_hist"][deg] = stats["deg_hist"].get(deg, 0) + 1
    if N is not None and N > stats["max_N"]:
        stats["max_N"] = N
    return Patch(m, r_arb, coeffs, err, N, tau, S)


def edge_arg_change(fn, a, b, lay, stats):
    """The continuous change of arg f along the straight edge from a to b (acb balls holding the true
    corners), as an arb ball. Raises Refuse when the edge cannot be covered."""
    diff = b - a
    length = diff.abs_upper()
    values = {}
    total = arb(0)

    def pt(t):
        return a + diff * arb_fr(t)

    def value_at(t, patch):
        v = values.get(t)
        if v is None:
            u = pt(t)
            if patch.S.contains(u):
                v = fn.point(u, patch.N, patch.tau)
            else:
                v = fn.point(u)
            stats["point_evals"] += 1
            if not (v.abs_lower() > 0):
                raise Refuse("the function may be 0 at a piece end (a zero on or very near the edge)")
            values[t] = v
        return v

    # patches: (t0, t1, depth, cap, fixed_rho)
    stack = [(Fraction(0), Fraction(1), 0, lay.rho_max, None)]
    while stack:
        t0, t1, depth, cap, fixed = stack.pop()
        tm = (t0 + t1) / 2
        pm = pt(tm)
        m = acb(pm.real.mid(), pm.imag.mid())
        r_arb = (length * arb_fr((t1 - t0) / 2) * (1 + arb(2) ** (-20)) + arb(2) ** (-60)).upper()
        r_f = float(r_arb)

        def halve(new_cap, new_fixed, why):
            if depth + 1 > lay.max_depth:
                raise Refuse("an edge patch was halved %d times (%s): a zero, a pole or a site of the "
                             "function on or very near the edge" % (depth, why))
            stack.append((tm, t1, depth + 1, new_cap, new_fixed))
            stack.append((t0, tm, depth + 1, new_cap, new_fixed))

        if fixed is None:
            allowed = min(cap, lay.site_frac * fn.site_dist(float(m.real), float(m.imag)))
            if r_f > lay.q * allowed:
                halve(cap, None, "size")
                continue
            rho_f = r_f / lay.q * (1.0 + 1e-9)
        else:
            rho_f = fixed
        res = build_patch(fn, m, r_arb, rho_f, lay, stats)
        if isinstance(res, str):
            if res == "degree":
                halve(cap, rho_f, "degree")       # same square, smaller pieces: a smaller ratio
            else:
                halve(rho_f / 2, None, res)       # a smaller square
            continue
        patch = res
        if depth > stats["max_patch_depth"]:
            stats["max_patch_depth"] = depth
        # pieces of this patch
        n0 = lay.n0
        pieces = [(t0 + (t1 - t0) * Fraction(i, n0), t0 + (t1 - t0) * Fraction(i + 1, n0), 0) for i in range(n0)]
        while pieces:
            s0, s1, pd = pieces.pop()
            half = (s1 - s0) / 2
            tb = arb_fr((s0 + s1) / 2) + arb(0, up_float(arb_fr(half)))
            H = a + diff * tb - patch.m
            B = patch.enclose(H)
            c = acb(B.real.mid(), B.imag.mid())
            c2 = c.real * c.real + c.imag * c.imag
            # Criterion 2.2 a. T = B conj(c). The test as the criteria write it, Re T > |c|^2 / 2, and with it
            # |Im T| < 1.7 Re T (1.7 < sqrt 3): every value of the enclosure is then within 60 degrees of the
            # direction of c, so two values on the piece differ in argument by under 120 degrees.
            T = B * c.conjugate()
            ok = bool((T.real * 2 - c2) > 0) and bool(abs(T.imag) * 10 < T.real * 17)
            if not ok:
                # The model's error was sized against |f| at the patch centre. Where |f| is much smaller on
                # this piece, halving the piece cannot help: give the piece a patch of its own (its own centre,
                # the same square, so a smaller ratio). Otherwise halve the piece.
                model_bound = not (arb(patch.err) * 8 < c.abs_lower())
                if model_bound or pd >= 3:
                    if depth + 1 > lay.max_depth:
                        raise Refuse("an edge patch was rebuilt %d times and a piece's enclosure still does not sit "
                                     "in a sector: a zero, a pole or a site of the function on or very near the edge" % depth)
                    stack.append((s0, s1, depth + 1, cap, rho_f))
                    continue
                if pd + 1 > lay.piece_depth:
                    raise Refuse("a piece was halved %d times and its enclosure still does not sit in a "
                                 "sector: a zero, a pole or a site of the function on or very near the edge" % pd)
                sm = (s0 + s1) / 2
                pieces.append((s0, sm, pd + 1))
                pieces.append((sm, s1, pd + 1))
                continue
            w0 = value_at(s0, patch)
            w1 = value_at(s1, patch)
            inc = (w1 / w0).arg()
            if not (inc.is_finite() and inc.rad() < 1e-6):
                raise Refuse("an argument step is not sharp")
            if not (abs(inc) < 2.2):
                raise Refuse("an argument step is not under 120 degrees (an enclosure fault)")
            total = total + inc
            stats["pieces"] += 1
            if pd > stats["max_piece_depth"]:
                stats["max_piece_depth"] = pd
    return total


def winding_from(total):
    """The whole number W with total = 2 pi W, from the ball total; Refuse unless it is certain."""
    w = total / (2 * arb.pi())
    if not (w.is_finite() and w.rad() < 0.01):
        raise Refuse("the winding ball is too wide")
    z = w.unique_fmpz()
    if z is None:
        raise Refuse("the winding ball holds no single whole number")
    return int(z)


# ---------------------------------------------------------------------------------------------------
# Pole sites
# ---------------------------------------------------------------------------------------------------

def exact_Q(n, s):
    """Q_n(s) = A_n + 4 A_(n-1) + A_(n-2) for an exact rational s, in exact rational arithmetic."""
    def A(j):
        if j < 0:
            return Fraction(0)
        v = Fraction(1)
        for i in range(j):
            v = v * (s + i) / (i + 1)
        return v
    return A(n) + 4 * A(n - 1) + A(n - 2)


def pole_status(pq, n, k):
    """('present' | 'absent' | 'undecided', why) for the site s = p - n + i k PER of the term n."""
    pq = Fraction(pq)
    if k == 0:
        s = pq - n
        if pq.denominator == 1:
            qv = exact_Q(n, s)
            if qv == 0:
                return "absent", "exact rational Q_n = 0"
            return "present", "exact rational Q_n nonzero"
    s = acb(arb_fr(pq) - n, k * per_ball())
    a2 = acb(0)
    a1 = acb(0)
    a = acb(1)
    for i in range(n):
        a2, a1 = a1, a
        a = a * (s + i) / (i + 1)
    qv = a + 4 * a1 + a2
    if qv.is_finite() and qv.abs_lower() > 0:
        return "present", "the ball for Q_n excludes 0"
    return "undecided", "the ball for Q_n holds 0"


# ---------------------------------------------------------------------------------------------------
# Zeros: Newton (not a proof step), Krawczyk (the proof), a search (not a proof step)
# ---------------------------------------------------------------------------------------------------

def newton(fn, z0, max_iter=60, tol_bits=190, guard=None):
    """Newton from the complex float z0; returns an exact acb midpoint or None. Not a proof step."""
    z = acb(z0.real, z0.imag)
    tol = arb(2) ** (-tol_bits)
    for _ in range(max_iter):
        try:
            got = fn.value_deriv(z, arb(2) ** (-220))
        except Refuse:
            return None
        if got is None:
            return None
        f, df, _n = got
        if not (df.abs_lower() > 0):
            return None
        step = f / df
        if not step.is_finite():
            return None
        z = z - step
        z = acb(z.real.mid(), z.imag.mid())
        if guard is not None and not guard(z):
            return None
        if step.abs_upper() < tol:
            return z
    return None


def to_grid(z):
    """The centre z (exact acb) rounded to whole units of 2^-GRID_BITS: (ix, iy) Python ints."""
    sc = arb(2) ** GRID_BITS
    ix = int((z.real * sc + arb(0.5)).floor().unique_fmpz())
    iy = int((z.imag * sc + arb(0.5)).floor().unique_fmpz())
    return ix, iy


def grid_acb(ix, iy):
    old = ctx.prec
    ctx.prec = max(old, GRID_BITS + 80)
    try:
        sc = arb(2) ** GRID_BITS
        z = acb(arb(ix) / sc, arb(iy) / sc)
    finally:
        ctx.prec = old
    return z


def _exact_fraction(a):
    """An exact arb (radius 0) as a Fraction; None when it is not exact or not finite."""
    if not (a.is_finite() and a.is_exact()):
        return None
    man, exp = a.man_exp()
    return Fraction(int(man)) * Fraction(2) ** int(exp)


def krawczyk(fn, ix, iy, w_log2):
    """The Krawczyk test for the recorded square: centre (ix, iy) 2^-GRID_BITS, half-width exactly 2^w_log2
    (the square box_bounds() returns, which place(), boxes_disjoint(), the second reading and the compare use).

    Arb cannot hold that square exactly: the ball X built below has a radius rounded up, about w (1 + 2^-29),
    so X is slightly larger than the recorded square. Two tests, both needed (fix 1, fault M1 of the check):
      1. K(X) lies in the interior of X: exactly one zero of f in X, a simple one, and that zero lies in K(X).
      2. K(X) lies strictly inside the recorded square, by exact comparison of fractions.
    Then the zero is in the recorded square, and it is the only one there because the recorded square lies in X.
    Returns (True, info) only when both hold."""
    m = grid_acb(ix, iy)
    if not (m.real.is_exact() and m.imag.is_exact()):
        return False, "the centre is not exact at this precision"
    w = 2.0 ** w_log2
    X = acb(m.real + arb(0, w), m.imag + arb(0, w))
    try:
        got_m = fn.value_deriv(m)
        got_X = fn.value_deriv(X)
    except Refuse as e:
        return False, "refused: %s" % e
    if got_m is None or got_X is None:
        return False, "the function is not finite on the square"
    fm = got_m[0]
    G = got_X[1]
    gmid = acb(G.real.mid(), G.imag.mid())
    if not (gmid.abs_lower() > 0):
        return False, "the derivative's midpoint is 0"
    Y = 1 / gmid
    Y = acb(Y.real.mid(), Y.imag.mid())
    if not (Y.is_finite() and Y.abs_lower() > 0):
        return False, "Y is 0 or not finite: the proof needs Y nonzero"
    D = acb(arb(0, w), arb(0, w))                 # X - m
    K = m - Y * fm + (1 - Y * G) * D
    if not K.is_finite():
        return False, "K is not finite"
    if not (X.real.contains_interior(K.real) and X.imag.contains_interior(K.imag)):
        return False, "K(X) is not inside X"
    # the recorded square, exactly as box_bounds() gives it; X must hold it, and K must lie strictly inside it
    xlo, xhi, ylo, yhi = box_bounds({"ix": ix, "iy": iy, "w_log2": w_log2})
    ends = [_exact_fraction(v) for v in (X.real.lower(), X.real.upper(), X.imag.lower(), X.imag.upper(),
                                         K.real.lower(), K.real.upper(), K.imag.lower(), K.imag.upper())]
    if any(v is None for v in ends):
        return False, "an end point of X or K is not an exact number"
    Xxlo, Xxhi, Xylo, Xyhi, Kxlo, Kxhi, Kylo, Kyhi = ends
    if not (Xxlo <= xlo and xhi <= Xxhi and Xylo <= ylo and yhi <= Xyhi):
        return False, "the Arb square X does not hold the recorded square"
    if not (xlo < Kxlo and Kxhi < xhi and ylo < Kylo and Kyhi < yhi):
        return False, "K(X) is inside the Arb square X but not strictly inside the recorded square of half-width 2^%d" % w_log2
    return True, {"contraction_log2": float(((1 - Y * G).abs_upper()).log().upper()) / math.log(2.0)}


def prove_zero(fn, z0, w_list=(-60, -90, -40), guard=None):
    """Newton from z0, then the Krawczyk test. Returns a dict (proven True) or (proven False, why)."""
    z = newton(fn, z0, guard=guard)
    if z is None:
        return {"proven": False, "why": "Newton did not converge"}
    ix, iy = to_grid(z)
    last = None
    for wl in w_list:
        ok, info = krawczyk(fn, ix, iy, wl)
        if ok:
            return {"proven": True, "ix": ix, "iy": iy, "w_log2": wl, "info": info}
        last = info
    return {"proven": False, "why": str(last), "ix": ix, "iy": iy}


def box_bounds(z):
    """Exact Fractions (xlo, xhi, ylo, yhi) of a proven square."""
    sc = 1 << GRID_BITS
    w = Fraction(2) ** z["w_log2"]
    x = Fraction(z["ix"], sc)
    y = Fraction(z["iy"], sc)
    return x - w, x + w, y - w, y + w


def boxes_disjoint(z1, z2):
    a = box_bounds(z1)
    b = box_bounds(z2)
    return a[1] < b[0] or b[1] < a[0] or a[3] < b[2] or b[3] < a[2]


# ---------------------------------------------------------------------------------------------------
# A grid of cells: windings, poles, counts, zero squares
# ---------------------------------------------------------------------------------------------------

def certify_grid(fn, xs, ys, site_of, starts, search=True, cell_layout=None, box_layout=None,
                 search_grid=(5, 24)):
    """xs: exact Fractions (column cuts, rising). ys: list of (arb ball, float) row cuts, rising.
    site_of(i, j) -> None or a dict {"n":, "k":, "status": 'present'|'absent'|'undecided', "why":}.
    starts: complex floats (in u). Returns the result dict; never raises for a refusal."""
    lay = Layout(**(cell_layout or CELL_LAYOUT))
    blay = Layout(**(box_layout or BOX_LAYOUT))
    stats = new_stats()
    bstats = new_stats()
    nx, ny = len(xs) - 1, len(ys) - 1
    reasons = []

    def corner(i, j):
        return acb(arb_fr(xs[i]), ys[j][0])

    vert = {}
    horiz = {}
    for i in range(nx + 1):
        for j in range(ny):
            try:
                vert[(i, j)] = edge_arg_change(fn, corner(i, j), corner(i, j + 1), lay, stats)
            except Refuse as e:
                vert[(i, j)] = None
                reasons.append("vertical edge (%d,%d) refused: %s" % (i, j, e))
    for i in range(nx):
        for j in range(ny + 1):
            try:
                horiz[(i, j)] = edge_arg_change(fn, corner(i, j), corner(i + 1, j), lay, stats)
            except Refuse as e:
                horiz[(i, j)] = None
                reasons.append("horizontal edge (%d,%d) refused: %s" % (i, j, e))

    cells = []
    for i in range(nx):
        for j in range(ny):
            cell = {"i": i, "j": j, "W": None, "P": None, "count": None, "pole": "none", "site": None,
                    "pole_why": "", "n_boxes": 0, "certified": False, "reasons": []}
            st = site_of(i, j)
            if st is not None:
                cell["site"] = [st["n"], st["k"]]
                cell["pole"] = st["status"]
                cell["pole_why"] = st["why"]
            es = [horiz[(i, j)], vert[(i + 1, j)], horiz[(i, j + 1)], vert[(i, j)]]
            if any(e is None for e in es):
                cell["reasons"].append("an edge of the cell was refused")
            else:
                try:
                    cell["W"] = winding_from(es[0] + es[1] - es[2] - es[3])
                except Refuse as e:
                    cell["reasons"].append("winding: %s" % e)
            if cell["pole"] == "undecided":
                cell["reasons"].append("the pole site is undecided (%s)" % cell["pole_why"])
            else:
                cell["P"] = 1 if cell["pole"] == "present" else 0
            if cell["W"] is not None and cell["P"] is not None:
                cell["count"] = cell["W"] + cell["P"]
                if cell["count"] < 0:
                    cell["reasons"].append("the count is negative")
            cells.append(cell)

    # the box's own walk, a different layout
    box_winding = None
    try:
        tot = (edge_arg_change(fn, corner(0, 0), corner(nx, 0), blay, bstats)
               + edge_arg_change(fn, corner(nx, 0), corner(nx, ny), blay, bstats)
               - edge_arg_change(fn, corner(0, ny), corner(nx, ny), blay, bstats)
               - edge_arg_change(fn, corner(0, 0), corner(0, ny), blay, bstats))
        box_winding = winding_from(tot)
    except Refuse as e:
        reasons.append("the box's own walk refused: %s" % e)

    # zeros
    def place(z):
        """The cell (i, j) whose open interior certainly holds the square, or None."""
        xlo, xhi, ylo, yhi = box_bounds(z)
        ci = None
        for i in range(nx):
            if xs[i] < xlo and xhi < xs[i + 1]:
                ci = i
                break
        if ci is None:
            return None
        ylo_a, yhi_a = arb_fr(ylo), arb_fr(yhi)
        for j in range(ny):
            if (ys[j][0] < ylo_a) and (yhi_a < ys[j + 1][0]):
                return ci, j
        return None

    zeros = []
    by_cell = {}
    dropped = []

    def try_add(z0, source, guard=None):
        z = prove_zero(fn, z0, guard=guard)
        if not z["proven"]:
            return z, None
        cij = place(z)
        if cij is None:
            z["proven"] = False
            z["why"] = "the square is not inside one open cell"
            return z, None
        for other in by_cell.get(cij, []):
            if not boxes_disjoint(z, other):
                return z, "duplicate"
        rec = {"cell": [cij[0], cij[1]], "ix": z["ix"], "iy": z["iy"], "w_log2": z["w_log2"],
               "source": source, "contraction_log2": round(z["info"]["contraction_log2"], 1)}
        by_cell.setdefault(cij, []).append(rec)
        zeros.append(rec)
        return z, cij

    for idx, z0 in enumerate(starts):
        z, where = try_add(z0, "map")
        if where is None:
            dropped.append({"start_index": idx, "start": [z0.real, z0.imag],
                            "why": z.get("why", "") if not z.get("proven") else "overlaps a square already counted"})

    # the search: only in cells whose count is known and is above their squares
    searched = 0
    if search:
        for cell in cells:
            cij = (cell["i"], cell["j"])
            if cell["count"] is None:
                continue
            need = cell["count"] - len(by_cell.get(cij, []))
            if need <= 0:
                continue
            x0, x1 = float(xs[cij[0]]), float(xs[cij[0] + 1])
            y0, y1 = ys[cij[1]][1], ys[cij[1] + 1][1]

            def guard(z, x0=x0, x1=x1, y0=y0, y1=y1):
                zx, zy = float(z.real), float(z.imag)
                return (x0 - 1.0 <= zx <= x1 + 1.0) and (y0 - 1.0 <= zy <= y1 + 1.0)

            gx, gy = search_grid
            cx, cy = (x0 + x1) / 2, (y0 + y1) / 2
            pts = [complex(x0 + (x1 - x0) * (a + 0.5) / gx, y0 + (y1 - y0) * (b + 0.5) / gy)
                   for a in range(gx) for b in range(gy)]
            pts.sort(key=lambda z: abs(z - complex(cx, cy)))
            for z0 in pts:
                if need <= 0:
                    break
                searched += 1
                z, where = try_add(z0, "search", guard=guard)
                if where == cij:
                    need -= 1

    for cell in cells:
        cij = (cell["i"], cell["j"])
        cell["n_boxes"] = len(by_cell.get(cij, []))
        if cell["count"] is not None and cell["n_boxes"] != cell["count"]:
            cell["reasons"].append("proven squares %d, count %d" % (cell["n_boxes"], cell["count"]))
        cell["certified"] = (not cell["reasons"]) and cell["count"] is not None

    poles_in_box = sum(1 for c in cells if c["pole"] == "present")
    cells_sum_w = None
    if all(c["W"] is not None for c in cells):
        cells_sum_w = sum(c["W"] for c in cells)
        if box_winding is not None and cells_sum_w != box_winding:
            reasons.append("the cells' windings add to %d, the box's own walk gives %d" % (cells_sum_w, box_winding))
    n_bad = sum(1 for c in cells if not c["certified"])
    if n_bad:
        reasons.append("%d cells not certified" % n_bad)
    certified = (not reasons) and box_winding is not None and cells_sum_w is not None
    count = sum(c["count"] for c in cells) if all(c["count"] is not None for c in cells) else None
    for k in ("deg_hist",):
        stats[k] = {str(a): b for a, b in sorted(stats[k].items())}
        bstats[k] = {str(a): b for a, b in sorted(bstats[k].items())}
    return {"certified": bool(certified), "reasons": reasons, "certified_count": count if certified else None,
            "count_sum": count, "box_winding": box_winding, "cells_sum_winding": cells_sum_w,
            "poles_in_box": poles_in_box, "n_cells": len(cells),
            "n_cells_certified": len(cells) - n_bad, "cells": cells, "zeros": zeros,
            "n_zero_boxes": len(zeros), "starts_in": len(starts), "starts_dropped": dropped,
            "zeros_from_map": sum(1 for z in zeros if z["source"] == "map"),
            "zeros_from_search": sum(1 for z in zeros if z["source"] == "search"),
            "search_starts_tried": searched, "stats": stats, "box_walk_stats": bstats}


# ---------------------------------------------------------------------------------------------------
# One row of the 10-25 map
# ---------------------------------------------------------------------------------------------------

def row_grid(pq):
    """(N0, xs, ys) for the row p: the grid of the criteria, section 2.1."""
    pq = Fraction(pq)
    N0 = math.ceil(pq + 12)
    xs = [Fraction(-n) + Fraction(1, 2) for n in range(N0 + 1, -1, -1)] + [Fraction(2)]
    per = per_ball()
    ys = [((k + arb(0.5)) * per, (k + 0.5) * PER_FLOAT) for k in range(-3, 3)]
    return N0, xs, ys


def certify_row(p_str, map_zeros_s, search=True):
    """p_str: the decimal row label as text ('5.05'). map_zeros_s: the 10-25 map's located zeros for the
    row as [re s, im s] floats. Returns the row's result dict."""
    setup()
    pq = Fraction(p_str)
    fn = PhiFn(pq)
    N0, xs, ys = row_grid(pq)

    def site_of(i, j):
        if i > N0:
            return None
        n, k = N0 - i, j - 2
        status, why = pole_status(pq, n, k)
        return {"n": n, "k": k, "status": status, "why": why}

    pf = float(pq)
    starts = [complex(z[0] - pf, z[1]) for z in map_zeros_s]
    res = certify_grid(fn, xs, ys, site_of, starts, search=search)
    res["p"] = p_str
    res["p_exact"] = "%d/%d" % (pq.numerator, pq.denominator)
    res["N0"] = N0
    res["core"] = VERSION
    res["grid_bits"] = GRID_BITS
    res["prec"] = PREC
    return res
