# cert1_core_2026-11-27.py (program cert1, 2026-11-27): certified zero counts and proven zero boxes for the PASS_SUM function Phi.
#
# Phi(s) = sum over n >= 0 of Q_n(s) rho_n(s), rho_n(s) = 1/(e^(L(n + s - p)) - 1), L = log 2 (xi = 1/2), Q_n = A_n + 4 A_(n-1) + A_(n-2),
# A_j(s) = C(s + j - 1, j) by A_(j+1) = A_j (s + j)/(j + 1); the formula of zeros_rerun_2026-11-27.py and zero_map_certified_2026-10-24.py.
# Work is done in u = s - p, so the poles sit at u = -n + i k PER (PER = 2 pi / L) whatever p is.
#
# RIGOR. Every number in a certified path is a complex BALL (centre + radius) in fixed point: an integer x stands for x * 2^-F (F = 256).
# A ball (x, y, r) is the set {(x + i y) 2^-F + e : |e| <= r 2^-F}. Each operation returns a ball that contains every exact result of
# the operation on members of its input balls: the centre is computed exactly in integers and then rounded by a known amount (floor), and
# that amount plus every propagated error is added to the radius, rounded up. Python integers are exact, so no step can lose a digit
# silently. The only transcendental values (log 2, pi, exp, cos, sin) come from mpmath.iv at precision F + 64 = 320 bits, and each one
# is WIDENED by 2^-298 before use (relative for exp, log 2 and pi; absolute for cos and sin), then converted to balls by rounding the
# lower end down and the upper end up. FIX 1 (fault T1): mpmath's interval exp is not always rounded outward (iv.exp of the point 2^-250
# returns the upper end 1 + 2^-250, below the true value), so the proof does not rest on mpmath rounding any transcendental function in
# the right direction. It rests on each such value being within 2^-300 of the true value (relative for exp, log 2, pi; absolute for cos,
# sin), which the widening covers with room. mpmath's interval add, subtract, multiply and divide are used as they are: each computes
# the exact result (or keeps a sticky bit) and then rounds it in the stated direction (libmpf.py mpf_add, mpf_mul, mpf_div), so they
# round outward by construction. No float and no plain mpmath value enters a certified path.
# (Ball arithmetic is interval arithmetic in midpoint-radius form, as in Arb; it is used because rectangle arithmetic for complex numbers
# grows by up to a factor sqrt 2 at each rotation, which over the 200-term recursion of A_j is useless; a ball does not grow on rotation.)
#
# The pieces, each explained in BUILD_RECORD_certified_2026-11-27.md:
#   tail_bound_units   the rigorous bound on |sum over n > N of Q_n rho_n| over a region (step 3 of the path, derived in the record)
#   PhiFn.series       Phi_N and Phi_N' over a ball, plus the tail bound over the same ball (step 2)
#   build_model        a polynomial model of Phi on a disc from 16 to 64 values on a circle, with a rigorous Cauchy and aliasing remainder
#   certify_edge       covers a cell edge by pieces whose enclosure ball D(c, R) has R < |c|/2; the winding number is read exactly from the
#                      quadrants of the centres c (each step turns under pi/3, so the quadrant index moves by -1, 0 or +1)
#   pole_status        each candidate pole s = p - n + 2 pi i k / L: Q_n shown nonzero by ball arithmetic, or shown exactly zero by integer
#                      arithmetic (whole p, k = 0, a removable site); anything else leaves the cell NOT CERTIFIED
#   krawczyk_box       K(X) = m - Y f(m) + (1 - Y f'(X))(X - m) inside the open square X proves exactly one zero in X
#   certify_row        all of the above for one row; the criteria are applied by the driver and written in the record
import json, math, os, sys, time, hashlib, random
from fractions import Fraction
from math import isqrt

import mpmath
from mpmath import iv
from mpmath.libmp import from_man_exp, round_floor, round_ceiling

F = 256
ONE = 1 << F
iv.prec = F + 64
CORE_VERSION = "cert_core_2026-11-27 v2 (fix 1)"


class SiteError(Exception):
    """a denominator ball holds 0: the region touches or comes too near a site of some rho_n (or of a test function)"""


class TailInvalid(Exception):
    """the tail bound's conditions (delta >= 1, g < 2) do not hold for this region and N"""


class BoxTooSmall(Exception):
    """FIX 1 (m6): a Krawczyk half-width too small for the Cauchy bound on the tail's derivative (3w - w15 must be positive; w = 1 unit
    gives 0)"""


# ----------------------------------------------------------------------------------------------------------- iv intervals <-> units
def _mpf_units(t, up):
    sign, man, exp, bc = t
    if not man:
        if exp == 0 and bc == 0:
            return 0
        raise ValueError("an interval end is inf or nan")
    v = -int(man) if sign else int(man)
    e = exp + F
    if e >= 0:
        return v << e
    k = -e
    return -((-v) >> k) if up else (v >> k)


def iv_units(x):
    """an ivmpf interval [a, b] -> (floor(a 2^F), ceil(b 2^F))"""
    a, b = x._mpi_
    return _mpf_units(a, False), _mpf_units(b, True)


def units_iv(lo, hi):
    """integers lo <= hi -> the ivmpf interval [lo 2^-F, hi 2^-F] (outward if the precision were short; at F + 64 bits it is exact
    for the magnitudes used here)"""
    return iv.make_mpf((from_man_exp(lo, -F, iv.prec, round_floor), from_man_exp(hi, -F, iv.prec, round_ceiling)))


def iv_real_ball(x):
    lo, hi = iv_units(x)
    c = (lo + hi) >> 1
    return (c, 0, hi - c)


def iv_rect_ball(re, im):
    rlo, rhi = iv_units(re)
    ilo, ihi = iv_units(im)
    cx = (rlo + rhi) >> 1
    cy = (ilo + ihi) >> 1
    rx = rhi - cx
    ry = ihi - cy
    return (cx, cy, isqrt(rx * rx + ry * ry) + 1)


def frac_units(q):
    """an exact rational -> (floor(q 2^F), radius 0 if exact else 1)"""
    q = Fraction(q)
    num = q.numerator << F
    c = num // q.denominator
    return c, (0 if c * q.denominator == num else 1)


# ----------------------------------------------------------------------------------------------------------- complex balls
def cb_add(a, b):
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2])


def cb_sub(a, b):
    return (a[0] - b[0], a[1] - b[1], a[2] + b[2])


def cb_mul(a, b):
    """tight: |centre| bounds by isqrt, so a chain of products does not inflate the radius"""
    ax, ay, ar = a
    bx, by, br = b
    x = (ax * bx - ay * by) >> F
    y = (ax * by + ay * bx) >> F
    if ar or br:
        ma = isqrt(ax * ax + ay * ay) + 1
        mb = isqrt(bx * bx + by * by) + 1
        rr = ma * br + mb * ar + ar * br
        return (x, y, ((rr + ONE - 1) >> F) + 2)
    return (x, y, 2)


def cb_mul_loose(a, b):
    """for balls whose radii are tiny (points): |centre| <= |x| + |y| (at most sqrt 2 too big); still a valid enclosure"""
    ax, ay, ar = a
    bx, by, br = b
    x = (ax * bx - ay * by) >> F
    y = (ax * by + ay * bx) >> F
    ma = (ax if ax >= 0 else -ax) + (ay if ay >= 0 else -ay) + 1
    mb = (bx if bx >= 0 else -bx) + (by if by >= 0 else -by) + 1
    rr = ma * br + mb * ar + ar * br
    return (x, y, ((rr + ONE - 1) >> F) + 2)


def cb_inv(a):
    """1/(c + e), |e| <= r < |c|: centre 1/c, radius r/(|c|(|c| - r)) with |c| >= isqrt(|c|^2)"""
    ax, ay, ar = a
    D = ax * ax + ay * ay
    cmin = isqrt(D)
    if cmin <= ar:
        raise SiteError("a denominator ball holds 0")
    x = (ax << (2 * F)) // D
    y = ((-ay) << (2 * F)) // D
    if ar:
        num = ar << (2 * F)
        den = cmin * (cmin - ar)
        return (x, y, -((-num) // den) + 2)
    return (x, y, 2)


def cb_div_int(a, k):
    """a / k for a positive integer k"""
    return (a[0] // k, a[1] // k, -((-a[2]) // k) + 2)


def cb_abs_up(a):
    return isqrt(a[0] * a[0] + a[1] * a[1]) + 1 + a[2]


def cb_excludes_zero_half(a):
    """True when the radius is under half the centre's modulus: 4 r^2 < x^2 + y^2, exact"""
    return 4 * a[2] * a[2] < a[0] * a[0] + a[1] * a[1]


def quadrant(x, y):
    """half-open quadrants of a nonzero point: 0 = [0, pi/2), 1 = [pi/2, pi), 2 = [pi, 3pi/2), 3 = [3pi/2, 2pi)"""
    if x > 0 and y >= 0:
        return 0
    if x <= 0 and y > 0:
        return 1
    if x < 0 and y <= 0:
        return 2
    return 3


def dq(q1, q2):
    """the step of the lifted quadrant index from q1 to q2 when the argument moves by under pi/2: -1, 0 or +1 (2 is impossible)"""
    d = ((q2 - q1 + 1) % 4) - 1
    if d == 2:
        raise RuntimeError("quadrant jump of two: the half-angle condition was violated")
    return d


# ----------------------------------------------------------------------------------------------------------- the guard (FIX 1, T1)
# The premise the proof keeps: at 320 bits, every value mpmath returns for exp, log 2 and pi is within relative 2^-300 of the true value,
# and every value it returns for cos and sin is within absolute 2^-300 (mpmath computes exp at 334 bits and cos, sin at 340 bits before
# its last rounding; the worst exp error the test checker measured was relative 2^-331 in 120,000 points). Each value is widened here by
# 2^-298 before use, through the interval product or sum, which mpmath rounds outward by construction. If e is the true value and
# |e' - e| <= 2^-300 e, then e' (1 - 2^-298) <= e <= e' (1 + 2^-298); the same with absolute errors for cos and sin.
GUARD_BITS = 298
REL_GUARD = iv.make_mpf((from_man_exp((1 << GUARD_BITS) - 1, -GUARD_BITS), from_man_exp((1 << GUARD_BITS) + 1, -GUARD_BITS)))
ABS_GUARD = iv.make_mpf((from_man_exp(-1, -GUARD_BITS), from_man_exp(1, -GUARD_BITS)))


def g_exp(x):
    """exp over the iv interval x, widened by relative 2^-298 (iv.exp itself is not always rounded outward)"""
    return iv.exp(x) * REL_GUARD


def g_cos(x):
    """cos over the iv interval x, widened by absolute 2^-298"""
    return iv.cos(x) + ABS_GUARD


def g_sin(x):
    """sin over the iv interval x, widened by absolute 2^-298"""
    return iv.sin(x) + ABS_GUARD


# ----------------------------------------------------------------------------------------------------------- constants
IV_L = iv.ln2 * REL_GUARD
IV_PI = iv.pi * REL_GUARD
L_BALL = iv_real_ball(IV_L)
NEG_L_BALL = (-L_BALL[0], 0, L_BALL[2])
PER_IV = 2 * IV_PI / IV_L
PER_BALL = iv_real_ball(PER_IV)


def ycut_ball(k):
    """(k + 1/2) PER as a real ball (k + 1/2 = -5/2 .. 5/2 gives the box edges -T and T, T = 5 pi / L)"""
    return iv_real_ball((iv.mpf(2 * k + 1) / 2) * PER_IV)


SMALL_R = 1 << (F - 60)   # radius up to 2^-60: 2^u by rectangle; above: by the centre times ball(1, e^(L r) - 1)
LOOSE_R = 1 << (F - 200)  # input radius up to 2^-200: the loose product is used in the series


def pow2_ball(u):
    """2^u = e^(L u) over the ball u (every exp, cos and sin value guarded: g_exp, g_cos, g_sin)"""
    ux, uy, ur = u
    if ur <= SMALL_R:
        X = units_iv(ux - ur, ux + ur)
        Y = units_iv(uy - ur, uy + ur)
        e = g_exp(IV_L * X)
        th = IV_L * Y
        return iv_rect_ball(e * g_cos(th), e * g_sin(th))
    E = pow2_ball((ux, uy, 0))
    blo, bhi = iv_units(g_exp(IV_L * units_iv(ur, ur)) - 1)
    return cb_mul(E, (ONE, 0, bhi))


_ROOTS = {}


def roots_of_unity(J):
    """omega^m = e^(2 pi i m / J), m = 0..J-1, as balls"""
    if J not in _ROOTS:
        out = []
        for m in range(J):
            th = 2 * IV_PI * iv.mpf(m) / J
            out.append(iv_rect_ball(g_cos(th), g_sin(th)))
        _ROOTS[J] = out
    return _ROOTS[J]


# ----------------------------------------------------------------------------------------------------------- the tail bound
def tail_bound_units(N, xmin_u, R_u, astar_u):
    """Upper bound (units) on |sum over n > N of Q_n(s) rho_n(s)| for every s = p + u in a region with
         inf Re u >= xmin_u (units), sup |s| <= R_u (units), max(|A_(N-1)|, |A_N|, |A_(N+1)|) <= astar_u (units) over the region.
       tau = 12 a* / ((2 - g)(2^D - 1)), D = floor(N + 1 + inf Re u) >= 1, g = max(1, (N + 1 + R)/(N + 2)) < 2.  (BUILD_RECORD, section 3)"""
    Dint = ((N + 1) * ONE + xmin_u) >> F
    if Dint < 1:
        raise TailInvalid("delta < 1")
    g_u = -((-((N + 1) * ONE + R_u)) // (N + 2))
    if g_u < ONE:
        g_u = ONE
    den2 = 2 * ONE - g_u
    if den2 <= 0:
        raise TailInvalid("g >= 2")
    num = 12 * astar_u * ONE
    den = den2 * ((1 << Dint) - 1)
    return -((-num) // den)


def astar_box_units(x0_u, x1_u, y0_u, y1_u, p_u_hi, N):
    """the standalone a*: sup over the rectangle u in [x0, x1] x [y0, y1] (units) of |A_j(p + u)| for j = N - 1, N, N + 1, by the product
    bound |A_j(s)| <= prod over i < j of U_i / (i + 1), U_i = sup |s + i| (exact integers, rounded up)"""
    ymax = max(abs(y0_u), abs(y1_u))
    best = 0
    prod_num = ONE   # running product in units
    for i in range(N + 1):
        if i >= N - 1:
            best = max(best, prod_num)
        xa = x0_u + p_u_hi + i * ONE
        xb = x1_u + p_u_hi + i * ONE
        xm = max(abs(xa), abs(xb)) + 2
        U = isqrt(xm * xm + ymax * ymax) + 1
        prod_num = -((-(prod_num * U)) // ((i + 1) * ONE))
    best = max(best, prod_num)
    return best


def tail_bound_box_units(x0_u, x1_u, y0_u, y1_u, p_ball, N):
    """the standalone tail bound over a rectangle in u (the test battery checks both this and the in-path version)"""
    px, pr = p_ball
    p_hi = px + pr
    a = astar_box_units(x0_u, x1_u, y0_u, y1_u, p_hi, N)
    xm = max(abs(x0_u + px), abs(x1_u + px)) + pr + 2
    ym = max(abs(y0_u), abs(y1_u))
    R_u = isqrt(xm * xm + ym * ym) + 1
    return tail_bound_units(N, x0_u, R_u, a)


# ----------------------------------------------------------------------------------------------------------- Phi
class Result(object):
    __slots__ = ("F", "G", "N", "tau")

    def __init__(self, Fb, Gb, N, tau):
        self.F, self.G, self.N, self.tau = Fb, Gb, N, tau


def decimal_p(p):
    """the row label as an exact rational: the shortest decimal that reads back as the double the 10-25 map used"""
    return Fraction(repr(float(p))) if not isinstance(p, (Fraction, str)) else Fraction(p)


class PhiFn(object):
    """Phi at one row, p an exact rational (the decimal row label)"""

    def __init__(self, p):
        self.p_frac = Fraction(p)
        px, pr = frac_units(self.p_frac)
        self.px, self.pr = px, pr
        self.N0 = int(math.ceil(self.p_frac + 12))
        self.p_int = int(self.p_frac) if self.p_frac.denominator == 1 else None
        self.name = "Phi p=%s" % self.p_frac

    def nearest_site(self, mx, my):
        """distance (units, a lower-rounded estimate used only to choose a disc radius) from u = mx + i my to the nearest site
        u = -n + i k PER, n >= 0, k any integer"""
        n = (-mx + (ONE >> 1)) >> F
        if n < 0:
            n = 0
        per = PER_BALL[0]
        k = (my + (per >> 1)) // per
        dx = mx + n * ONE
        dy = my - k * per
        return isqrt(dx * dx + dy * dy)

    def series(self, u, N=None, tau_target=None, deriv=False):
        """Phi_N (and Phi_N') over the ball u, with the tail bound tau over u. N fixed, or the first N (checked every 4 terms) whose
        tail bound is at most tau_target."""
        ux, uy, ur = u
        sx, sy, sr = self.px + ux, uy, self.pr + ur
        mul = cb_mul if ur > LOOSE_R else cb_mul_loose
        inv = cb_inv
        zx, zy, zr = pow2_ball(u)
        a0 = (ONE, 0, 0)
        a1 = (0, 0, 0)
        a2 = (0, 0, 0)
        fx = fy = fr = 0
        if deriv:
            d0 = (0, 0, 0)
            d1 = (0, 0, 0)
            d2 = (0, 0, 0)
            gx = gy = gr = 0
        xmin_u = ux - ur
        R_u = isqrt(sx * sx + sy * sy) + 1 + sr
        nmin = max(8, (-xmin_u >> F) + 4, (R_u >> F) + 4)
        n = 0
        tau = None
        while True:
            q = (a0[0] + 4 * a1[0] + a2[0], a0[1] + 4 * a1[1] + a2[1], a0[2] + 4 * a1[2] + a2[2])
            rho = inv((zx - ONE, zy, zr))
            t = mul(q, rho)
            fx += t[0]
            fy += t[1]
            fr += t[2]
            sn = (sx + n * ONE, sy, sr)
            if deriv:
                qd = (d0[0] + 4 * d1[0] + d2[0], d0[1] + 4 * d1[1] + d2[1], d0[2] + 4 * d1[2] + d2[2])
                rhod = mul(NEG_L_BALL, mul((zx, zy, zr), mul(rho, rho)))
                td1 = mul(qd, rho)
                td2 = mul(q, rhod)
                gx += td1[0] + td2[0]
                gy += td1[1] + td2[1]
                gr += td1[2] + td2[2]
                dn = cb_div_int(cb_add(mul(d0, sn), a0), n + 1)
                d2, d1, d0 = d1, d0, dn
            an = cb_div_int(mul(a0, sn), n + 1)
            a2, a1, a0 = a1, a0, an
            zx <<= 1
            zy <<= 1
            zr <<= 1
            if N is not None:
                if n >= N:
                    break
            elif n >= nmin and (n & 3) == 0:
                try:
                    tau = tail_bound_units(n, xmin_u, R_u, max(cb_abs_up(a0), cb_abs_up(a1), cb_abs_up(a2)))
                except TailInvalid:
                    tau = None
                if tau is not None and tau <= tau_target:
                    break
                if n > 4000:
                    raise TailInvalid("no N up to 4000 met the tail target")
            n += 1
        if tau is None or N is not None:
            tau = tail_bound_units(n, xmin_u, R_u, max(cb_abs_up(a0), cb_abs_up(a1), cb_abs_up(a2)))
        return Result((fx, fy, fr), (gx, gy, gr) if deriv else None, n, tau)

    def site_list(self):
        return None

    # ---- the candidate poles in the box
    def site_Q(self, n, k):
        """Q_n at s = p - n + i k PER: ('exact', integer value) for a whole p and k = 0; else ('ball', ball)"""
        if k == 0 and self.p_int is not None:
            s = self.p_int - n

            def A(j):
                if j < 0:
                    return 0
                num = 1
                for i in range(j):
                    num *= s + i
                return num // math.factorial(j)
            return "exact", A(n) + 4 * A(n - 1) + A(n - 2)
        sx = self.px - n * ONE
        sy = k * PER_BALL[0]
        sr = self.pr + abs(k) * PER_BALL[2] + 1
        a0, a1, a2 = (ONE, 0, 0), (0, 0, 0), (0, 0, 0)
        for j in range(n):
            a2, a1, a0 = a1, a0, cb_div_int(cb_mul(a0, (sx + j * ONE, sy, sr)), j + 1)
        q = (a0[0] + 4 * a1[0] + a2[0], a0[1] + 4 * a1[1] + a2[1], a0[2] + 4 * a1[2] + a2[2])
        return "ball", q


# ----------------------------------------------------------------------------------------------------------- known-answer test functions
class TestFn(object):
    """g(u) = prod (u - z_i) * prod 1/(2^(u - c_j) - 1) * [Q_n(p + u) rho_n(u) if term] * [2^u - 2^a if expo]; built from the same balls,
    the same 2^u and the same reciprocal as Phi; exact zeros and poles known in advance"""

    def __init__(self, name, zeros=(), poles_c=(), term=None, expo=None):
        self.name = name
        self.zeros = [(frac_units(Fraction(z[0]))[0], frac_units(Fraction(z[1]))[0]) for z in zeros]
        self.poles_c = [frac_units(Fraction(c))[0] for c in poles_c]
        self.term = term          # (n, p) for Q_n(p + u) rho_n(u)
        self.expo = None if expo is None else frac_units(Fraction(expo))[0]

    def nearest_site(self, mx, my):
        per = PER_BALL[0]
        best = None
        cs = list(self.poles_c)
        if self.term is not None:
            cs.append(-self.term[0] * ONE)
        for c in cs:
            k = (my + (per >> 1)) // per
            dx = mx - c
            dy = my - k * per
            d = isqrt(dx * dx + dy * dy)
            best = d if best is None else min(best, d)
        return best if best is not None else 4 * ONE

    def series(self, u, N=None, tau_target=None, deriv=False):
        ux, uy, ur = u
        f = (ONE, 0, 0)
        g = (0, 0, 0)
        for zx, zy in self.zeros:
            fac = (ux - zx, uy - zy, ur)
            g = cb_add(cb_mul(g, fac), f)
            f = cb_mul(f, fac)
        for c in self.poles_c:
            z = pow2_ball((ux - c, uy, ur))
            r = cb_inv((z[0] - ONE, z[1], z[2]))
            rd = cb_mul(NEG_L_BALL, cb_mul(z, cb_mul(r, r)))
            g = cb_add(cb_mul(g, r), cb_mul(f, rd))
            f = cb_mul(f, r)
        if self.term is not None:
            n, p = self.term
            px, pr = frac_units(Fraction(p))
            s = (px + ux, uy, pr + ur)
            a0, a1, a2 = (ONE, 0, 0), (0, 0, 0), (0, 0, 0)
            d0, d1, d2 = (0, 0, 0), (0, 0, 0), (0, 0, 0)
            for j in range(n):
                sj = (s[0] + j * ONE, s[1], s[2])
                dn = cb_div_int(cb_add(cb_mul(d0, sj), a0), j + 1)
                an = cb_div_int(cb_mul(a0, sj), j + 1)
                a2, a1, a0 = a1, a0, an
                d2, d1, d0 = d1, d0, dn
            q = (a0[0] + 4 * a1[0] + a2[0], a0[1] + 4 * a1[1] + a2[1], a0[2] + 4 * a1[2] + a2[2])
            qd = (d0[0] + 4 * d1[0] + d2[0], d0[1] + 4 * d1[1] + d2[1], d0[2] + 4 * d1[2] + d2[2])
            e = pow2_ball(u)
            z = (e[0] << n, e[1] << n, e[2] << n)
            r = cb_inv((z[0] - ONE, z[1], z[2]))
            rd = cb_mul(NEG_L_BALL, cb_mul(z, cb_mul(r, r)))
            tf = cb_mul(q, r)
            tg = cb_add(cb_mul(qd, r), cb_mul(q, rd))
            g = cb_add(cb_mul(g, tf), cb_mul(f, tg))
            f = cb_mul(f, tf)
        if self.expo is not None:
            e = pow2_ball(u)
            ea = pow2_ball((self.expo, 0, 0))
            te = cb_sub(e, ea)
            tg = cb_mul(L_BALL, e)
            g = cb_add(cb_mul(g, te), cb_mul(f, tg))
            f = cb_mul(f, te)
        return Result(f, g if deriv else None, 0, 0)


# ----------------------------------------------------------------------------------------------------------- the patch model
class Cfg(object):
    def __init__(self, **kw):
        self.q_max = Fraction(2, 5)        # patch radius at most 0.4 of the analyticity disc
        self.rho_max = ONE                 # disc radius at most 1
        self.rho_frac = Fraction(11, 20)   # disc radius 0.55 of the distance to the nearest site
        self.tau_patch = 1 << (F - 64)     # tail target in a patch model: 2^-64
        self.tau_kraw = 1 << (F - 140)     # tail target at a Krawczyk centre: 2^-140
        self.sub0 = 4                      # first sub-pieces of a patch
        self.min_sub = 1 << (F - 90)       # a sub-piece shorter than 2^-90 means the edge is refused
        self.max_depth = 48                # patch halvings before an edge is refused
        self.Js = (16, 32, 64)
        for k, v in kw.items():
            setattr(self, k, v)


class Stats(object):
    def __init__(self):
        self.patches = 0
        self.evals = 0
        self.subpieces = 0
        self.max_depth = 0
        self.max_N = 0
        self.J_hist = {16: 0, 32: 0, 64: 0}
        self.splits = 0
        self.min_margin_bits = None   # smallest log2(|c| / R) over accepted pieces


def alias_bound_units(M_u, r_u, rho_u, J):
    """E = M q^J (2 - q^J) / ((1 - q)(1 - q^J)), q = r / rho, rounded up (units)"""
    q = -((-(r_u * ONE)) // rho_u)
    if q >= ONE:
        return None
    qJ = ONE
    for _ in range(J):
        qJ = -((-(qJ * q)) >> F)
    if qJ >= ONE:
        return None
    num = M_u * qJ * (2 * ONE - qJ)
    den = (ONE - q) * (ONE - qJ)
    return -((-num) // den)


def build_model(fn, mx, my, r_u, rho_u, cfg, st):
    """polynomial model of fn on D(m, r): returns dict(coeffs, E, r, mx, my, N, J) or raises SiteError"""
    disk = fn.series((mx, my, rho_u), tau_target=cfg.tau_patch)
    st.evals += 1
    N = disk.N
    st.max_N = max(st.max_N, N)
    M = cb_abs_up(disk.F)
    fm = fn.series((mx, my, 0), N=N).F
    st.evals += 1
    fabs = isqrt(fm[0] * fm[0] + fm[1] * fm[1])
    J = None
    for Jc in cfg.Js:
        E = alias_bound_units(M, r_u, rho_u, Jc)
        if E is not None and 64 * (E + disk.tau) <= fabs:
            J = Jc
            break
    if J is None:
        J = cfg.Js[-1]
        E = alias_bound_units(M, r_u, rho_u, J)
        if E is None:
            raise SiteError("patch radius not under the disc radius")
    st.J_hist[J] = st.J_hist.get(J, 0) + 1
    W = roots_of_unity(J)
    vals = []
    for j in range(J):
        wx, wy, wr = W[j]
        pt = (mx + ((r_u * wx) >> F), my + ((r_u * wy) >> F), ((r_u * wr + ONE - 1) >> F) + 2)
        vals.append(fn.series(pt, N=N).F)
    st.evals += J
    lg = J.bit_length() - 1
    coeffs = []
    for k in range(J):
        sx = sy = sr = 0
        for j in range(J):
            w = W[(j * k) % J]
            t = cb_mul_loose(vals[j], (w[0], -w[1], w[2]))
            sx += t[0]
            sy += t[1]
            sr += t[2]
        coeffs.append((sx >> lg, sy >> lg, ((sr + J - 1) >> lg) + 2))
    dcoeffs = [(k * c[0], k * c[1], k * c[2]) for k, c in enumerate(coeffs)][1:]
    return dict(coeffs=coeffs, dcoeffs=dcoeffs, E=E + disk.tau, r=r_u, mx=mx, my=my, N=N, J=J, M=M, tau=disk.tau)


def horner(coeffs, t, mul):
    acc = coeffs[-1]
    for c in reversed(coeffs[:-1]):
        acc = mul(acc, t)
        acc = (acc[0] + c[0], acc[1] + c[1], acc[2] + c[2])
    return acc


def piece_enclosure(model, tc, trad):
    """ball holding fn over the sub-piece whose t = h/r values lie in ball(tc, trad): P(tc) + sup|P'| trad + E"""
    pc = horner(model["coeffs"], (tc[0], tc[1], tc[2]), cb_mul_loose)
    pd = horner(model["dcoeffs"], (tc[0], tc[1], tc[2] + trad), cb_mul)
    sup = cb_abs_up(pd)
    R = pc[2] + ((sup * trad + ONE - 1) >> F) + model["E"] + 2
    return (pc[0], pc[1], R)


def _choose_rho(fn, mx, my, cfg):
    d = fn.nearest_site(mx, my)
    rho = (d * cfg.rho_frac.numerator) // cfg.rho_frac.denominator
    return min(rho, cfg.rho_max)


def certify_edge(fn, kind, fixed, a, b, eps, cfg, st=None):
    """kind 'v': the segment x = fixed, y from a to b; kind 'h': y = fixed (a cut's centre, eps its radius), x from a to b (units, a < b).
    Returns dict(ok, quads summary) or dict(ok=False, reason). The pieces are in order from a to b."""
    if st is None:
        st = Stats()
    quads = []

    def point(c):
        return (fixed, c) if kind == "v" else (c, fixed)

    def tball(model, z0, z1):
        """t = h / r over the sub-piece [z0, z1] of the edge, as a ball"""
        r = model["r"]
        if kind == "v":
            num = (z0 + z1 - 2 * model["my"]) << F
            tc = (0, num // (2 * r), 2)
        else:
            num = (z0 + z1 - 2 * model["mx"]) << F
            tc = (num // (2 * r), 0, 2)
        trad = -((-((z1 - z0 + 2 * eps + 2) << F)) // (2 * r)) + 2
        return tc, trad

    def arc(z0, z1, depth):
        st.max_depth = max(st.max_depth, depth)
        if depth > cfg.max_depth:
            return ("edge refused: more than %d halvings of a patch (a zero, a pole or a site of the function on or extremely near the "
                    "edge)" % cfg.max_depth)
        c = (z0 + z1) >> 1
        hl = max(c - z0, z1 - c)
        r_u = hl + eps + 4
        mx, my = point(c)
        rho = _choose_rho(fn, mx, my, cfg)
        if r_u * cfg.q_max.denominator > rho * cfg.q_max.numerator:
            st.splits += 1
            return arc(z0, c, depth + 1) or arc(c, z1, depth + 1)
        model = None
        for attempt in range(3):
            try:
                model = build_model(fn, mx, my, r_u, rho, cfg, st)
                break
            except SiteError:
                rho = rho * 7 // 10
                if r_u * cfg.q_max.denominator > rho * cfg.q_max.numerator:
                    break
        if model is None:
            st.splits += 1
            return arc(z0, c, depth + 1) or arc(c, z1, depth + 1)
        st.patches += 1
        n0 = cfg.sub0
        bounds = [z0 + ((z1 - z0) * i) // n0 for i in range(n0)] + [z1]
        stack = [(bounds[i], bounds[i + 1]) for i in range(n0 - 1, -1, -1)]
        got = []
        while stack:
            y0, y1 = stack.pop()
            tc, trad = tball(model, y0, y1)
            enc = piece_enclosure(model, tc, trad)
            st.subpieces += 1
            if cb_excludes_zero_half(enc):
                got.append(quadrant(enc[0], enc[1]))
                cabs = isqrt(enc[0] * enc[0] + enc[1] * enc[1])
                mb = cabs.bit_length() - max(enc[2], 1).bit_length()
                st.min_margin_bits = mb if st.min_margin_bits is None else min(st.min_margin_bits, mb)
                continue
            cabs = isqrt(enc[0] * enc[0] + enc[1] * enc[1])
            if 4 * model["E"] >= cabs:
                st.splits += 1
                return arc(z0, c, depth + 1) or arc(c, z1, depth + 1)
            if y1 - y0 < cfg.min_sub:
                return ("edge refused: a piece of length under 2^-90 still holds 0 in its enclosure (a zero, a pole or a site of the "
                        "function on or extremely near the edge)")
            ym = (y0 + y1) >> 1
            stack.append((ym, y1))
            stack.append((y0, ym))
        quads.extend(got)
        return None

    try:
        err = arc(a, b, 0)
    except (TailInvalid, RecursionError) as ex:
        err = "edge refused: %s" % ex
    if err:
        return dict(ok=False, reason=err)
    s = 0
    try:
        for i in range(len(quads) - 1):
            s += dq(quads[i], quads[i + 1])
    except RuntimeError as ex:
        return dict(ok=False, reason="edge refused: %s" % ex)
    return dict(ok=True, q_first=quads[0], q_last=quads[-1], S=s, pieces=len(quads))


def loop_winding(oriented):
    """oriented: list of (edge result, forward?) in counter-clockwise order. Returns the winding number (exact) or raises."""
    parts = []
    for e, fwd in oriented:
        if not e["ok"]:
            return None
        parts.append((e["q_first"], e["q_last"], e["S"]) if fwd else (e["q_last"], e["q_first"], -e["S"]))
    tot = 0
    for i, (qf, ql, s) in enumerate(parts):
        tot += s
        nxt = parts[(i + 1) % len(parts)]
        tot += dq(ql, nxt[0])
    if tot % 4:
        raise RuntimeError("quadrant total not a multiple of 4")
    return tot // 4


# ----------------------------------------------------------------------------------------------------------- Newton and Krawczyk
def newton_refine(fn, ux, uy, tau_target, iters=40):
    """not a certified path: finds a good centre for the Krawczyk box (any centre is allowed by the theorem)"""
    N = None
    for it in range(iters):
        try:
            if N is None:
                res = fn.series((ux, uy, 0), tau_target=tau_target, deriv=True)
                N = res.N
            else:
                res = fn.series((ux, uy, 0), N=N, deriv=True)
            step = cb_mul(res.F, cb_inv((res.G[0], res.G[1], 0)))
        except (SiteError, TailInvalid):
            return ux, uy, it, False
        ux -= step[0]
        uy -= step[1]
        if abs(step[0]) + abs(step[1]) < (1 << (F - 150)):
            return ux, uy, it + 1, True
    return ux, uy, iters, False


def value_at(fn, mx, my, tau_target):
    """Phi at the exact point m, with its tail: the ball Phi_N(m) + D(0, tau)"""
    fm = fn.series((mx, my, 0), tau_target=tau_target)
    return (fm.F[0], fm.F[1], fm.F[2] + fm.tau)


def deriv_over_square(fn, mx, my, w, tau_target):
    """Phi' over the disc D(m, w15), w15 >= w sqrt 2 (so over the square of half-width w): Phi_N' over D(m, 3w) plus the Cauchy bound
    tau(D(m, 3w)) / (3w - w15) on the tail's derivative. Returns (ball, w15)."""
    w15 = (3 * w + 1) // 2 + 1
    w2 = 3 * w
    if w2 <= w15:
        raise BoxTooSmall("half-width %d units: 3w - w15 = %d is not positive, no Cauchy bound" % (w, w2 - w15))
    dd = fn.series((mx, my, w2), tau_target=tau_target, deriv=True)
    tauD = -((-(dd.tau * ONE)) // (w2 - w15)) if dd.tau else 0
    return (dd.G[0], dd.G[1], dd.G[2] + tauD), w15


def krawczyk_box(fn, mx, my, w, tau_target):
    """X = [mx - w, mx + w] x [my - w, my + w] (units, exact). True when K(X) lies inside the open square X, which proves exactly one
    zero of fn in X (BUILD_RECORD, section 6). Returns (ok, info)."""
    try:
        f = value_at(fn, mx, my, tau_target)
        G, w15 = deriv_over_square(fn, mx, my, w, tau_target)
        Yc = cb_inv((G[0], G[1], 0))
        Y = (Yc[0], Yc[1], 0)
        if Y[0] == 0 and Y[1] == 0:
            # FIX 1 (m7): the proof needs Y nonzero. Y = 0 would also fail the containment below (sup |1 - Y g| = 1, so the radius is at
            # least w15 > w), but the premise is tested here, by name.
            return False, dict(error="Y = 0: the proof needs Y nonzero")
        yf = cb_mul(Y, f)
        c1 = (mx - yf[0], my - yf[1], yf[2])
        yg = cb_mul(Y, G)
        c2 = (ONE - yg[0], -yg[1], yg[2])
        k2 = cb_abs_up(c2)
        R = c1[2] + ((k2 * w15 + ONE - 1) >> F) + 2
        okx = abs(c1[0] - mx) + R < w
        oky = abs(c1[1] - my) + R < w
        return (okx and oky), dict(k2_bits=(k2.bit_length() - F), R=R, w=w)
    except (SiteError, TailInvalid, BoxTooSmall) as e:
        return False, dict(error=str(e))


# ----------------------------------------------------------------------------------------------------------- exact decimal strings
def units_dec(v, digits, up):
    """v 2^-F to `digits` places, rounded down (up=False) or up (up=True), from integers only"""
    scale = 10 ** digits
    num = v * scale
    q = -((-num) >> F) if up else (num >> F)
    sign = "-" if q < 0 else ""
    q = abs(q)
    s = str(q).rjust(digits + 1, "0")
    return "%s%s.%s" % (sign, s[:-digits], s[-digits:])


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for blk in iter(lambda: f.read(1 << 20), b""):
            h.update(blk)
    return h.hexdigest()


# ----------------------------------------------------------------------------------------------------------- one row
def row_geometry(fn):
    N0 = fn.N0
    X = [(-(2 * N0 + 1)) << (F - 1)] + [(2 * (i - N0) + 1) << (F - 1) for i in range(N0 + 1)] + [2 << F]
    Y = [ycut_ball(k) for k in range(-3, 3)]
    return X, Y


def pole_status(fn, n, k):
    """'present' when Q_n(p - n + i k PER) is shown nonzero (ball) or is a nonzero integer (exact); 'absent' when it is exactly 0
    (a whole p, k = 0: a removable site); 'undecided' otherwise"""
    kind, v = fn.site_Q(n, k)
    if kind == "exact":
        return ("present" if v != 0 else "absent"), "exact integer Q_n = %d" % v
    D = v[0] * v[0] + v[1] * v[1]
    if isqrt(D) > v[2]:
        return "present", "ball |Q_n| > radius (log2 |Q_n| about %d)" % (isqrt(D).bit_length() - F)
    return "undecided", "ball holds 0"


def tail_only(fn, u, N):
    """the tail bound over the ball u for truncation N, from the A_j recursion alone (no rho_n, so the ball may hold sites of the
    terms n <= N; the tail's own conditions are checked as always)"""
    ux, uy, ur = u
    sx, sy, sr = fn.px + ux, uy, fn.pr + ur
    a0, a1, a2 = (ONE, 0, 0), (0, 0, 0), (0, 0, 0)
    for n in range(N + 1):
        a2, a1, a0 = a1, a0, cb_div_int(cb_mul(a0, (sx + n * ONE, sy, sr)), n + 1)
    R_u = isqrt(sx * sx + sy * sy) + 1 + sr
    return tail_bound_units(N, ux - ur, R_u, max(cb_abs_up(a0), cb_abs_up(a1), cb_abs_up(a2)))


def enclose(fn, u, tau_target, rt_frac=Fraction(1, 8)):
    """Phi and Phi' over the ball u = (x, y, r), each with its tail. Phi: Phi_N(u) + tau(u). Phi': Phi_N'(u) + tau(D) / rt by Cauchy,
    D = the concentric ball of radius r + rt (rt = 1/8), whose tail bound comes from tail_only. Returns (Phi ball, Phi' ball)."""
    ux, uy, ur = u
    small = fn.series(u, tau_target=tau_target, deriv=True)
    rt = (ONE * rt_frac.numerator) // rt_frac.denominator
    tD = tail_only(fn, (ux, uy, ur + rt), small.N)
    tauD = -((-(tD * ONE)) // rt)
    return (small.F[0], small.F[1], small.F[2] + small.tau), (small.G[0], small.G[1], small.G[2] + tauD)


def certify_grid(fn, X, Y, site_of_cell, pole_fn, zeros_u, cfg=None, cfg_box=None, progress=None):
    """The counting machinery, the same for Phi and for the known-answer test functions.
    X: exact column cuts (units, increasing); Y: row cuts as real balls (centre, 0, radius), increasing; cell (i, j) = [X_i, X_i+1] x
    [Y_j, Y_j+1]. site_of_cell(i, j) -> a candidate pole site or None; pole_fn(site) -> ('present' | 'absent' | 'undecided', why).
    zeros_u: approximate zeros as (ux, uy) units. Returns (result, timing); result holds only integers, strings and booleans."""
    cfg = cfg or Cfg()
    cfg_box = cfg_box or Cfg(q_max=Fraction(7, 20), sub0=6)
    t_start = time.time()
    st = Stats()
    nx = len(X) - 1
    ny = len(Y) - 1
    timing = {}
    t0 = time.time()
    vert = {}
    hor = {}
    for i in range(nx + 1):
        for j in range(ny):
            vert[(i, j)] = certify_edge(fn, "v", X[i], Y[j][0], Y[j + 1][0], max(Y[j][2], Y[j + 1][2]), cfg, st)
        if progress:
            progress("vertical line %d of %d done" % (i + 1, nx + 1))
    for j in range(ny + 1):
        for i in range(nx):
            hor[(i, j)] = certify_edge(fn, "h", Y[j][0], X[i], X[i + 1], Y[j][2], cfg, st)
    timing["grid_s"] = round(time.time() - t0, 1)
    # the box's own walk: the four outer edges whole, with their own patch layout (cfg_box)
    t0 = time.time()
    stb = Stats()
    bottom = certify_edge(fn, "h", Y[0][0], X[0], X[nx], Y[0][2], cfg_box, stb)
    right = certify_edge(fn, "v", X[nx], Y[0][0], Y[ny][0], max(Y[0][2], Y[ny][2]), cfg_box, stb)
    top = certify_edge(fn, "h", Y[ny][0], X[0], X[nx], Y[ny][2], cfg_box, stb)
    left = certify_edge(fn, "v", X[0], Y[0][0], Y[ny][0], max(Y[0][2], Y[ny][2]), cfg_box, stb)
    box_reasons = [e["reason"] for e in (bottom, right, top, left) if not e["ok"]]
    W_box = None
    if not box_reasons:
        try:
            W_box = loop_winding([(bottom, True), (right, True), (top, False), (left, False)])
        except RuntimeError as ex:
            box_reasons.append("winding read failed: %s" % ex)
    timing["box_walk_s"] = round(time.time() - t0, 1)
    cells = []
    for i in range(nx):
        for j in range(ny):
            loop = [(hor[(i, j)], True), (vert[(i + 1, j)], True), (hor[(i, j + 1)], False), (vert[(i, j)], False)]
            reasons = [e["reason"] for e, _ in loop if not e["ok"]]
            W = None
            if not reasons:
                try:
                    W = loop_winding(loop)
                except RuntimeError as ex:
                    reasons.append("winding read failed: %s" % ex)
            site = site_of_cell(i, j)
            if site is None:
                ps, why = "none", "no candidate site in this cell"
            else:
                ps, why = pole_fn(site)
            P = {"present": 1, "absent": 0, "none": 0}.get(ps)
            if ps == "undecided":
                reasons.append("pole at %s undecided" % (site,))
            count = (W + P) if (W is not None and P is not None) else None
            cells.append(dict(i=i, j=j, W=W, site=None if site is None else (list(site) if isinstance(site, (list, tuple)) else [str(site)]), pole=ps, pole_why=why, P=P, count=count,
                              reasons=reasons, boxes=[]))
    cell_at = {(c["i"], c["j"]): c for c in cells}
    # the zeros: Newton (not a certified path) finds a centre, a Krawczyk box proves the zero
    t0 = time.time()
    zrows = []
    for idx, (ux, uy) in enumerate(zeros_u):
        ux, uy, its, conv = newton_refine(fn, ux, uy, cfg.tau_kraw)
        ci = cj = None
        for i in range(nx):
            if X[i] < ux < X[i + 1]:
                ci = i
        for j in range(ny):
            if Y[j][0] + Y[j][2] < uy < Y[j + 1][0] - Y[j + 1][2]:
                cj = j
        rec = dict(index=idx, newton_iters=its, newton_converged=conv, cell=None if ci is None or cj is None else [ci, cj], proven=False)
        if ci is not None and cj is not None:
            dmin = min(ux - X[ci], X[ci + 1] - ux, uy - (Y[cj][0] + Y[cj][2]), (Y[cj + 1][0] - Y[cj + 1][2]) - uy)
            w0 = min(1 << (F - 64), dmin // 4)
            tries = [w0, w0 >> 24]
            if (w0 << 24) < dmin // 4:
                tries.append(w0 << 24)
            for w in tries:
                if w <= 0:
                    continue
                ok, info = krawczyk_box(fn, ux, uy, w, cfg.tau_kraw)
                if ok:
                    inside = (X[ci] < ux - w and ux + w < X[ci + 1] and Y[cj][0] + Y[cj][2] < uy - w and uy + w < Y[cj + 1][0] - Y[cj + 1][2])
                    rec.update(proven=inside, ux=ux, uy=uy, w=w, w_log2=w.bit_length() - 1 - F, k2_log2=info["k2_bits"])
                    if inside:
                        cell_at[(ci, cj)]["boxes"].append(idx)
                    break
                rec["last_fail"] = str(info)
        zrows.append(rec)
    timing["zeros_s"] = round(time.time() - t0, 1)
    # the checks of criteria 3 and 4
    zr_by = {z["index"]: z for z in zrows}
    for c in cells:
        bx = [zr_by[k] for k in c["boxes"]]
        disjoint = True
        for a in range(len(bx)):
            for b in range(a + 1, len(bx)):
                A, B = bx[a], bx[b]
                if not (A["ux"] + A["w"] < B["ux"] - B["w"] or B["ux"] + B["w"] < A["ux"] - A["w"]
                        or A["uy"] + A["w"] < B["uy"] - B["w"] or B["uy"] + B["w"] < A["uy"] - A["w"]):
                    disjoint = False
        if not disjoint:
            c["reasons"].append("two proven boxes overlap")
        if c["count"] is not None and len(bx) != c["count"]:
            c["reasons"].append("proven boxes %d, certified count %d" % (len(bx), c["count"]))
        c["n_boxes"] = len(bx)
        c["certified"] = not c["reasons"]
    unproven = [z["index"] for z in zrows if not z["proven"]]
    sumW = sum(c["W"] for c in cells) if all(c["W"] is not None for c in cells) else None
    sumP = sum(c["P"] for c in cells) if all(c["P"] is not None for c in cells) else None
    sum_counts = sum(c["count"] for c in cells) if all(c["count"] is not None for c in cells) else None
    adds_up = (W_box is not None and sumW is not None and sumP is not None and sum_counts == W_box + sumP)
    reasons = []
    if box_reasons:
        reasons.append("box walk: " + "; ".join(box_reasons))
    if not adds_up:
        reasons.append("cells do not add up to the box (sum of counts %s, box winding %s, poles %s)" % (sum_counts, W_box, sumP))
    bad = [c for c in cells if not c["certified"]]
    if bad:
        reasons.append("%d cells not certified: %s" % (len(bad), "; ".join("cell (%d,%d): %s" % (c["i"], c["j"], ", ".join(c["reasons"]))
                                                                       for c in bad[:6])))
    if unproven:
        reasons.append("%d zeros without a proven box: %s" % (len(unproven), unproven[:12]))
    if sum_counts is not None and len(zeros_u) != sum_counts:
        reasons.append("the located list holds %d zeros, the certified count is %d" % (len(zeros_u), sum_counts))
    result = dict(core=CORE_VERSION, certified=(not reasons), reasons=reasons, certified_count=sum_counts, box_winding=W_box,
                  poles_in_box=sumP, cells_sum_winding=sumW, located_in=len(zeros_u), n_cells=len(cells),
                  n_cells_certified=sum(1 for c in cells if c["certified"]), n_zero_boxes=len(zrows) - len(unproven),
                  stats=dict(patches=st.patches, evals=st.evals, subpieces=st.subpieces, max_depth=st.max_depth, max_N=st.max_N,
                             J_hist={str(k): v for k, v in sorted(st.J_hist.items())}, splits=st.splits, min_margin_bits=st.min_margin_bits,
                             box_walk=dict(patches=stb.patches, evals=stb.evals, max_depth=stb.max_depth, max_N=stb.max_N)),
                  cells=[dict(i=c["i"], j=c["j"], W=c["W"], site=c["site"], pole=c["pole"], pole_why=c["pole_why"], P=c["P"], count=c["count"],
                              n_boxes=c["n_boxes"], certified=c["certified"], reasons=c["reasons"]) for c in cells],
                  zeros=[dict(index=z["index"], cell=z["cell"], proven=z["proven"], newton_converged=z["newton_converged"],
                              w_log2=z.get("w_log2"), k2_log2=z.get("k2_log2"), last_fail=z.get("last_fail"),
                              u_box_units=None if "w" not in z else [str(z["ux"] - z["w"]), str(z["ux"] + z["w"]), str(z["uy"] - z["w"]),
                                                                       str(z["uy"] + z["w"])])
                         for z in zrows])
    timing["total_s"] = round(time.time() - t_start, 1)
    return result, timing


def certify_row(fn, zeros_s, cfg=None, cfg_box=None, progress=None):
    """one row of Phi: zeros_s are the located zeros (re, im) of s as Fractions; returns (result, timing)"""
    X, Y = row_geometry(fn)
    N0 = fn.N0

    def site_of_cell(i, j):
        return (N0 - i, j - 2) if i <= N0 else None

    def pole_fn(site):
        return pole_status(fn, site[0], site[1])

    zeros_u = [(frac_units(Fraction(zr) - fn.p_frac)[0], frac_units(Fraction(zi))[0]) for zr, zi in zeros_s]
    res, timing = certify_grid(fn, X, Y, site_of_cell, pole_fn, zeros_u, cfg, cfg_box, progress)
    for z in res["zeros"]:
        if z["u_box_units"] is not None:
            x0, x1, y0, y1 = (int(v) for v in z["u_box_units"])
            z["s_box"] = [units_dec(fn.px - fn.pr + x0, 30, False), units_dec(fn.px + fn.pr + x1, 30, True),
                          units_dec(y0, 30, False), units_dec(y1, 30, True)]
    res = dict(p=str(fn.p_frac), N0=N0, **res)
    return res, timing
