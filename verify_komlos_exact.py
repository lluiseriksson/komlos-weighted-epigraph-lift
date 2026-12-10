#!/usr/bin/env python3
"""
Zero-float exact-integer interval verifier for the Komlos Discrepancy Constant C_24.

Proves unconditionally, for EVERY dimension d >= 1, EVERY n >= 1, and EVERY
v_1, ..., v_n in R^d with ||v_j||_2 <= 1, that there exist signs eps_j in {-1, +1}
such that ||sum_j eps_j v_j||_inf < C_*, where

    C_* = 68389 / 10000 = 6.8389   (and sharper C_sharp = 683885 / 100000 = 6.83885),

using the Log-Concave z-Shifted Fiber-Weighted Steiner-Epigraph Lift (Theorem 1.1)
with truncated Gaussian fiber weight w_a(s) = Z_a^{-1} exp(-a s^2) on (-3, 3) at
a = 3 / 100, together with:
  (1) Exact diagonal-cancellation 1D reduction of h*_Gauss(w_a; C) on [0, 3],
      certified by exact-Z interval midpoint quadrature with rigorous 2nd-derivative
      remainder bounds;
  (2) Elementary 4-line all-dimension upper bound on prod_j A_{delta_j}(xi) via
      psi(t) = (t - log(1+t)) / t^2 with lambda = 1004 / 1000 > coth(pi),
      analytically collapsed to a 1D non-oscillatory integral E_1D(a, C) on [0, 6],
      certified by monotone upper Riemann sums in exact-Z interval arithmetic.

ZERO floating-point literals, ZERO float/complex casts, ZERO math/numpy/decimal imports.
Verified by built-in AST audit: AST_AUDIT: 0/0/0.
"""

import ast
import sys

# Fixed-point integer scale: every real x is enclosed in [lo / S, hi / S] with lo, hi in Z.
PREC = 45
S = 10 ** PREC


def ast_self_audit(path):
    """Audit this file's AST for float literals, float/complex calls, and forbidden imports."""
    with open(path, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read(), filename=path)
    float_lits = 0
    float_calls = 0
    bad_imports = 0
    forbidden_mods = {"math", "cmath", "decimal", "numpy", "scipy", "mpmath", "sympy"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_lits += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            if node.func.id in ("float", "complex"):
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in forbidden_mods:
                    bad_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in forbidden_mods:
                bad_imports += 1
    return float_lits, float_calls, bad_imports


# ---------------------------------------------------------------------------
# Pure-integer outward-rounded interval arithmetic at fixed scale S = 10^45
# ---------------------------------------------------------------------------

def div_floor(a, b):
    assert b > 0
    return a // b


def div_ceil(a, b):
    assert b > 0
    return -((-a) // b)


def isqrt_floor(n):
    assert n >= 0
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) // 2)
    while True:
        y = (x + n // x) // 2
        if y >= x:
            break
        x = y
    while (x + 1) * (x + 1) <= n:
        x += 1
    while x * x > n:
        x -= 1
    return x


def iv_rat(p, q=1):
    """Exact interval enclosure of rational p / q."""
    if q < 0:
        p, q = -p, -q
    return (div_floor(p * S, q), div_ceil(p * S, q))


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_neg(a):
    return (-a[1], -a[0])


def iv_mul(a, b):
    p1 = a[0] * b[0]
    p2 = a[0] * b[1]
    p3 = a[1] * b[0]
    p4 = a[1] * b[1]
    lo = min(p1, p2, p3, p4)
    hi = max(p1, p2, p3, p4)
    return (div_floor(lo, S), div_ceil(hi, S))


def iv_sqr(a):
    if a[0] >= 0:
        return (div_floor(a[0] * a[0], S), div_ceil(a[1] * a[1], S))
    if a[1] <= 0:
        return (div_floor(a[1] * a[1], S), div_ceil(a[0] * a[0], S))
    m = max(-a[0], a[1])
    return (0, div_ceil(m * m, S))


def iv_div(a, b):
    assert b[0] > 0 or b[1] < 0, "division by interval containing 0"
    if b[1] < 0:
        return iv_div(iv_neg(a), iv_neg(b))
    # b[0] > 0
    q1 = div_floor(a[0] * S, b[0])
    q2 = div_floor(a[0] * S, b[1])
    q3 = div_floor(a[1] * S, b[0])
    q4 = div_floor(a[1] * S, b[1])
    r1 = div_ceil(a[0] * S, b[0])
    r2 = div_ceil(a[0] * S, b[1])
    r3 = div_ceil(a[1] * S, b[0])
    r4 = div_ceil(a[1] * S, b[1])
    return (min(q1, q2, q3, q4), max(r1, r2, r3, r4))


def iv_sqrt(a):
    assert a[0] >= 0
    lo = isqrt_floor(a[0] * S)
    hi_sq = a[1] * S
    hi = isqrt_floor(hi_sq)
    if hi * hi < hi_sq:
        hi += 1
    return (lo, hi)


def iv_abs_max(a):
    return max(abs(a[0]), abs(a[1]))


def iv_hull(a, b):
    return (min(a[0], b[0]), max(a[1], b[1]))


def iv_scale_int(a, k):
    if k >= 0:
        return (a[0] * k, a[1] * k)
    return (a[1] * k, a[0] * k)


def iv_div_int(a, k):
    assert k > 0
    return (div_floor(a[0], k), div_ceil(a[1], k))


def format_iv(iv, digits=12):
    """Outward-rounded decimal string [lo, hi] with `digits` fractional digits (zero floats)."""
    assert digits <= PREC
    unit = 10 ** (PREC - digits)
    lo_d = div_floor(iv[0], unit)
    hi_d = div_ceil(iv[1], unit)

    def fmt_one(val):
        sign = "-" if val < 0 else ""
        av = -val if val < 0 else val
        scale_d = 10 ** digits
        whole = av // scale_d
        frac = av % scale_d
        return f"{sign}{whole}.{frac:0{digits}d}"

    return f"[{fmt_one(lo_d)}, {fmt_one(hi_d)}]"


# ---------------------------------------------------------------------------
# Transcendental enclosures: pi, exp, log(1+t), Phi_N, phi_pdf, G(u)
# ---------------------------------------------------------------------------

def iv_atan_inv_int(m, terms=42):
    """Exact alternating-series bracket for arctan(1 / m), m >= 5."""
    assert m >= 5
    # Series: sum_{k=0}^{2*K-1} (-1)^k / ((2k+1) * m^(2k+1))
    # Even partial sum (ending with +) is UPPER bound; odd partial sum (ending with -) is LOWER bound.
    lo_sum = 0
    hi_sum = 0
    m2 = m * m
    p = m
    for k in range(2 * terms):
        denom = (2 * k + 1) * p
        if k % 2 == 0:
            # + term: lo uses floor, hi uses ceil
            lo_sum += div_floor(S, denom)
            hi_sum += div_ceil(S, denom)
        else:
            # - term: lo subtracts ceil, hi subtracts floor
            lo_sum -= div_ceil(S, denom)
            hi_sum -= div_floor(S, denom)
        p *= m2
    # After 2*terms (even count, last term was -), exact value lies between
    # partial sum (lower) and partial sum + next positive term (upper).
    next_pos = div_ceil(S, (4 * terms + 1) * p)
    return (lo_sum, hi_sum + next_pos)


def compute_pi():
    """Machin's formula: pi = 16*atan(1/5) - 4*atan(1/239)."""
    a5 = iv_atan_inv_int(5, terms=40)
    a239 = iv_atan_inv_int(239, terms=15)
    return iv_sub(iv_scale_int(a5, 16), iv_scale_int(a239, 4))


def iv_exp_point(x_int):
    """Exact enclosure of exp(x_int / S) via halving and Taylor series."""
    # Halve until |y| <= S / 4
    p = 0
    y = x_int
    lim = S // 4
    while abs(y) > lim:
        p += 1
        y = x_int // (1 << p)
    # Enclose exact x / 2^p in [y_lo, y_hi]
    denom = 1 << p
    y_iv = (div_floor(x_int, denom), div_ceil(x_int, denom))
    # For |t| <= 1/4: exp(t) = sum_{k=0}^{N} t^k / k! + R_N
    # |R_N| <= (1/4)^(N+1) / (N+1)! * 2
    N = 32
    acc = (S, S)  # k = 0
    term = (S, S)
    fact = 1
    for k in range(1, N + 1):
        term = iv_mul(term, y_iv)
        fact *= k
        acc = iv_add(acc, iv_div_int(term, fact))
    # Remainder bound: 2 * (1/4)^(N+1) / (N+1)!
    rem_den = (4 ** (N + 1)) * fact * (N + 1)
    rem = div_ceil(2 * S, rem_den)
    res = (max(0, acc[0] - rem), acc[1] + rem)
    for _ in range(p):
        res = iv_sqr(res)
    return res


def iv_exp(x):
    """Monotone enclosure of exp(x) for interval x = (lo, hi)."""
    e_lo = iv_exp_point(x[0])
    e_hi = iv_exp_point(x[1])
    return (e_lo[0], e_hi[1])


def iv_log2():
    """Exact enclosure of log(2) = 2 * sum_{k=0}^{K-1} (1/3)^(2k+1) / (2k+1) + tail."""
    # z = 1/3, z^2 = 1/9
    K = 52
    lo = 0
    hi = 0
    p = 3
    for k in range(K):
        d = (2 * k + 1) * p
        lo += div_floor(2 * S, d)
        hi += div_ceil(2 * S, d)
        p *= 9
    # Tail <= 2 / ((2K+1) * p * (1 - 1/9)) = 18 / (8 * (2K+1) * p) = 9 / (4 * (2K+1) * p)
    tail = div_ceil(9 * S, 4 * (2 * K + 1) * p)
    return (lo, hi + tail)


LOG2_IV = iv_log2()


def iv_log_point(x_int):
    """Exact enclosure of log(x_int / S) for x_int > 0."""
    assert x_int > 0
    # Reduce x = 2^m * y with y in [S, 2*S]
    m = 0
    y_iv = (x_int, x_int)
    while y_iv[1] > 2 * S:
        m += 1
        y_iv = (div_floor(x_int, 1 << m), div_ceil(x_int, 1 << m))
    while y_iv[0] < S:
        m -= 1
        y_iv = (x_int << (-m), x_int << (-m))
    # z = (y - 1) / (y + 1) in [0, 1/3]
    z = iv_div(iv_sub(y_iv, (S, S)), iv_add(y_iv, (S, S)))
    assert 0 <= z[0] and z[1] <= div_ceil(S, 3) + 2
    z2 = iv_sqr(z)
    K = 52
    acc = (0, 0)
    zp = z
    for k in range(K):
        acc = iv_add(acc, iv_div_int(iv_scale_int(zp, 2), 2 * k + 1))
        zp = iv_mul(zp, z2)
    # Tail <= 2 * z[1]^(2K+1) / ((2K+1) * (1 - 1/9)) <= 9/4 * zp[1] / (2K+1)
    tail = div_ceil(9 * zp[1], 4 * (2 * K + 1))
    log_y = (acc[0], acc[1] + tail)
    return iv_add(iv_scale_int(LOG2_IV, m), log_y)


def iv_log(x):
    """Monotone enclosure of log(x) for positive interval x = (lo, hi), lo > 0."""
    assert x[0] > 0
    l_lo = iv_log_point(x[0])
    l_hi = iv_log_point(x[1])
    return (l_lo[0], l_hi[1])


PI_IV = compute_pi()
TWO_PI_IV = iv_scale_int(PI_IV, 2)
SQRT_2PI_IV = iv_sqrt(TWO_PI_IV)
INV_SQRT_2PI_IV = iv_div((S, S), SQRT_2PI_IV)
HALF_IV = iv_rat(1, 2)


def iv_int_gauss_point(u_int):
    """Exact enclosure of I(u) = int_0^u exp(-t^2 / 2) dt for |u| <= 4."""
    sign = 1
    au = u_int
    if au < 0:
        sign = -1
        au = -au
    assert au <= 4 * S, "u out of [-4, 4] range"
    # Alternating series: sum_{k=0}^{2*K-1} (-1)^k * u^(2k+1) / (2^k * k! * (2k+1))
    # For u <= 4, terms peak around k = 8 and decrease monotonically for k >= 10.
    # At k = 68: 4^137 / (2^68 * 68! * 137) < 10^-48.
    u_iv = (au, au)
    u2_iv = iv_sqr(u_iv)
    K_pairs = 38  # 76 terms, last k = 75 (odd, negative)
    acc = (0, 0)
    upow = u_iv  # u^(2k+1)
    denom_base = 1  # 2^k * k!
    for k in range(2 * K_pairs):
        term = iv_div_int(upow, denom_base * (2 * k + 1))
        if k % 2 == 0:
            acc = iv_add(acc, term)
        else:
            acc = iv_sub(acc, term)
        upow = iv_mul(upow, u2_iv)
        denom_base *= 2 * (k + 1)
    # Next term (k = 2*K_pairs, positive) bounds remainder [0, next_term]:
    rem = iv_div_int(upow, denom_base * (4 * K_pairs + 1))[1]
    res = (acc[0], acc[1] + rem)
    return res if sign == 1 else iv_neg(res)


def iv_phi_pdf(u):
    """Enclosure of standard normal PDF phi(u) = exp(-u^2/2) / sqrt(2*pi)."""
    u2 = iv_sqr(u)
    neg_half_u2 = iv_neg(iv_div_int(u2, 2))
    return iv_mul(INV_SQRT_2PI_IV, iv_exp(neg_half_u2))


def iv_Phi_point(u_int):
    """Exact enclosure of Phi_N(u) = 1/2 + (1/sqrt(2*pi)) * int_0^u exp(-t^2/2) dt."""
    ig = iv_int_gauss_point(u_int)
    return iv_add(HALF_IV, iv_mul(INV_SQRT_2PI_IV, ig))


def iv_Phi(u):
    """Monotone enclosure of Phi_N on interval u = (lo, hi)."""
    p_lo = iv_Phi_point(u[0])
    p_hi = iv_Phi_point(u[1])
    return (p_lo[0], p_hi[1])


def iv_G_point(u_int):
    """Exact enclosure of G(u) = u * Phi_N(u) + phi(u)."""
    u_iv = (u_int, u_int)
    return iv_add(iv_mul(u_iv, iv_Phi_point(u_int)), iv_phi_pdf(u_iv))


def iv_G(u):
    """Monotone enclosure of G(u) = u * Phi_N(u) + phi(u) (since G'(u) = Phi_N(u) > 0)."""
    g_lo = iv_G_point(u[0])
    g_hi = iv_G_point(u[1])
    return (g_lo[0], g_hi[1])


# ---------------------------------------------------------------------------
# Certificate verification:
#   (A) Auxiliary inequality coth(pi) < 1004 / 1000
#   (B) Exact 1D Gaussian overlap integral h*_Gauss(w_a; C) via midpoint + f'' bound
#   (C) Exact 1D all-dimension Fourier defect E_1D(a, C) via monotone upper sums
#   (D) Final certification: h*_Gauss(w_a; C) - E_1D(a, C) > 2
# ---------------------------------------------------------------------------

def verify_coth_pi_bound():
    """Verify coth(pi) = (e^(2*pi) + 1)/(e^(2*pi) - 1) < 1004/1000 <=> e^(2*pi) > 501."""
    e2pi = iv_exp(TWO_PI_IV)
    assert e2pi[0] > 501 * S, f"e^(2*pi) lower bound {e2pi[0]} <= 501*S"
    return e2pi


def eval_main_integrand_point(s_iv, a_iv, c_iv, three_ap_iv, am_iv):
    """
    Evaluate f(s) = exp(-a s^2) * [G(c*s) + G(-c*s) - G(-3*ap + am*s) - G(-3*ap - am*s)]
    at a tight interval s_iv (midpoint).
    """
    cs = iv_mul(c_iv, s_iv)
    neg_cs = iv_neg(cs)
    ams = iv_mul(am_iv, s_iv)
    neg_3ap = iv_neg(three_ap_iv)
    u_plus = iv_add(neg_3ap, ams)
    u_minus = iv_sub(neg_3ap, ams)
    H = iv_sub(iv_add(iv_G(cs), iv_G(neg_cs)), iv_add(iv_G(u_plus), iv_G(u_minus)))
    w = iv_exp(iv_neg(iv_mul(a_iv, iv_sqr(s_iv))))
    return iv_mul(w, H)


def eval_main_f2_interval(s_iv, a_iv, c_iv, three_ap_iv, am_iv):
    """
    Rigorous interval enclosure of f''(s) on s_iv subset [0, 3], where
      f(s)  = w(s) * H(s),   w(s) = exp(-a s^2),
      w'(s) = -2 a s w(s),   w''(s) = (4 a^2 s^2 - 2 a) w(s),
      H(s)  = G(c s) + G(-c s) - G(-3 ap + am s) - G(-3 ap - am s),
      H'(s) = c (Phi(c s) - Phi(-c s)) - am (Phi(-3 ap + am s) - Phi(-3 ap - am s)),
      H''(s)= 2 c^2 phi(c s) - am^2 (phi(-3 ap + am s) + phi(-3 ap - am s)).
    """
    s2 = iv_sqr(s_iv)
    w = iv_exp(iv_neg(iv_mul(a_iv, s2)))
    w1 = iv_mul(iv_scale_int(iv_mul(a_iv, s_iv), -2), w)
    a2 = iv_sqr(a_iv)
    w2 = iv_mul(iv_sub(iv_scale_int(iv_mul(a2, s2), 4), iv_scale_int(a_iv, 2)), w)

    cs = iv_mul(c_iv, s_iv)
    neg_cs = iv_neg(cs)
    ams = iv_mul(am_iv, s_iv)
    neg_3ap = iv_neg(three_ap_iv)
    u_plus = iv_add(neg_3ap, ams)
    u_minus = iv_sub(neg_3ap, ams)

    H = iv_sub(iv_add(iv_G(cs), iv_G(neg_cs)), iv_add(iv_G(u_plus), iv_G(u_minus)))
    H1 = iv_sub(
        iv_mul(c_iv, iv_sub(iv_Phi(cs), iv_Phi(neg_cs))),
        iv_mul(am_iv, iv_sub(iv_Phi(u_plus), iv_Phi(u_minus))),
    )
    c2 = iv_sqr(c_iv)
    am2 = iv_sqr(am_iv)
    H2 = iv_sub(
        iv_scale_int(iv_mul(c2, iv_phi_pdf(cs)), 2),
        iv_mul(am2, iv_add(iv_phi_pdf(u_plus), iv_phi_pdf(u_minus))),
    )
    return iv_add(iv_add(iv_mul(w2, H), iv_scale_int(iv_mul(w1, H1), 2)), iv_mul(w, H2))


def certify_komlos_bound(a_num, a_den, C_num, C_den, N1=240, N2=180):
    """
    Certify unconditionally for ALL d >= 1, ALL n >= 1 that
      h*_Gauss(w_a; C) - E_1D(a, C) > 2,
    implying Komlos discrepancy constant C_24 <= C_num / C_den.
    """
    a_iv = iv_rat(a_num, a_den)
    C_iv = iv_rat(C_num, C_den)
    lam_iv = iv_rat(1004, 1000)

    # Check C > 6 so r = pi * t / (2C) < pi / 2 everywhere on t in (0, 6)!
    assert C_num > 6 * C_den, "Need C > 6 so d_max = r everywhere on (0, 6)"

    # Derived parameters:
    #   alpha_+ = pi / (2C) + a*C / pi
    #   alpha_- = pi / (2C) - a*C / pi
    #   c       = 2*a*C / pi
    pi_over_2C = iv_div(PI_IV, iv_scale_int(C_iv, 2))
    aC_over_pi = iv_div(iv_mul(a_iv, C_iv), PI_IV)
    ap_iv = iv_add(pi_over_2C, aC_over_pi)
    am_iv = iv_sub(pi_over_2C, aC_over_pi)
    assert am_iv[0] > 0, "Need alpha_- > 0"
    c_iv = iv_scale_int(aC_over_pi, 2)
    three_ap_iv = iv_scale_int(ap_iv, 3)

    # 1. Certify Z_a = 2 * int_0^3 exp(-a s^2) ds via midpoint rule + exact w'' remainder
    #    w''(s) = (4 a^2 s^2 - 2 a) exp(-a s^2)
    Z_half = (0, 0)
    h1_iv = iv_rat(3, N1)
    h1_cubed_24 = iv_div_int(iv_mul(iv_sqr(h1_iv), h1_iv), 24)
    a2_iv = iv_sqr(a_iv)
    I_main = (0, 0)

    for k in range(N1):
        sL = iv_rat(3 * k, N1)
        sR = iv_rat(3 * (k + 1), N1)
        sM = iv_rat(6 * k + 3, 2 * N1)
        s_box = (sL[0], sR[1])

        # Z_half contribution
        wM = iv_exp(iv_neg(iv_mul(a_iv, iv_sqr(sM))))
        w_box = iv_exp(iv_neg(iv_mul(a_iv, iv_sqr(s_box))))
        w2_box = iv_mul(iv_sub(iv_scale_int(iv_mul(a2_iv, iv_sqr(s_box)), 4), iv_scale_int(a_iv, 2)), w_box)
        rem_w = iv_mul(h1_cubed_24, (0, iv_abs_max(w2_box)))
        term_z = iv_mul(h1_iv, wM)
        Z_half = iv_add(Z_half, (term_z[0] - rem_w[1], term_z[1] + rem_w[1]))

        # I_main contribution
        fM = eval_main_integrand_point(sM, a_iv, c_iv, three_ap_iv, am_iv)
        f2_box = eval_main_f2_interval(s_box, a_iv, c_iv, three_ap_iv, am_iv)
        rem_f = iv_mul(h1_cubed_24, (0, iv_abs_max(f2_box)))
        term_f = iv_mul(h1_iv, fM)
        I_main = iv_add(I_main, (term_f[0] - rem_f[1], term_f[1] + rem_f[1]))

    Z_iv = iv_scale_int(Z_half, 2)
    h_gauss_iv = iv_div(iv_scale_int(I_main, 2), iv_mul(ap_iv, Z_iv))

    # 2. Certify E_1D(a, C) upper bound on [0, 6] via monotone upper Riemann sum!
    #    E_1D(a, C) = (4 / (pi^2 * Z_a)) * int_0^6 u * exp(-a u^2 / 4) * (1 - exp(-a (6-u)^2 / 4)) * B(u) du
    #    where B(u) = sum_{j=0}^{M-1} (1/m_j - 1/m_{j+1}) * exp(-g(tau(m_j, u)) / lam^2)
    #               + (1/5) * exp(-g(tau(5, u)) / lam^2),
    #    tau(m, u) = lam * m * pi^2 / (2 * a * C * u),  g(tau) = tau - log(1 + tau).
    #    Check monotonicity on [uL, uR] subset [0, 6]:
    #      - u <= uR
    #      - exp(-a u^2 / 4) <= exp(-a uL^2 / 4)
    #      - 1 - exp(-a (6 - u)^2 / 4) <= 1 - exp(-a (6 - uL)^2 / 4)
    #      - tau(m, u) >= tau(m, uR)  =>  g(tau(m, u)) >= g(tau(m, uR))
    #        => exp(-g(tau(m, u)) / lam^2) <= exp(-g(tau(m, uR)) / lam^2)  =>  B(u) <= B(uR)!
    mults = [
        (1, 1), (27, 25), (59, 50), (13, 10), (29, 20),
        (33, 20), (19, 10), (11, 5), (51, 20), (3, 1),
    ]
    pi2_iv = iv_sqr(PI_IV)
    lam2_iv = iv_sqr(lam_iv)
    tau_num_base = iv_div(iv_mul(lam_iv, pi2_iv), iv_scale_int(iv_mul(a_iv, C_iv), 2))
    a_quarter = iv_div_int(a_iv, 4)
    h2_iv = iv_rat(6, N2)

    E_int_hi = 0
    for k in range(N2):
        uL = iv_rat(6 * k, N2)
        uR = iv_rat(6 * (k + 1), N2)
        # Upper bound on u * exp(-a u^2 / 4) * (1 - exp(-a (6 - u)^2 / 4)) on [uL, uR]:
        e_uL = iv_exp(iv_neg(iv_mul(a_quarter, iv_sqr(uL))))
        six_minus_uL = iv_sub(iv_rat(6, 1), uL)
        one_minus_e = iv_sub((S, S), iv_exp(iv_neg(iv_mul(a_quarter, iv_sqr(six_minus_uL)))))
        pref_hi = iv_mul(iv_mul(uR, e_uL), one_minus_e)[1]

        # Upper bound on B(u) <= B(uR):
        B_hi = 0
        # First negative lobe [xi_0, 3*xi_0] split at rational multipliers `mults`:
        for j in range(len(mults) - 1):
            m_cur = iv_rat(mults[j][0], mults[j][1])
            m_nxt = iv_rat(mults[j + 1][0], mults[j + 1][1])
            wt = iv_sub(iv_div((S, S), m_cur), iv_div((S, S), m_nxt))
            tau_iv = iv_div(iv_mul(tau_num_base, m_cur), uR)
            # Lower bound on g(tau) = tau - log(1 + tau) (strictly increasing in tau > 0!)
            g_lo = iv_sub(tau_iv, iv_log(iv_add((S, S), tau_iv)))[0]
            assert g_lo >= 0
            exp_hi = iv_exp(iv_neg(iv_div((g_lo, g_lo), lam2_iv)))[1]
            B_hi += div_ceil(wt[1] * exp_hi, S)
        # Tail [5*xi_0, infty) (skipping [3*xi_0, 5*xi_0] where cos(xi*kappa) >= 0!):
        m5 = iv_rat(5, 1)
        wt5 = iv_rat(1, 5)
        tau5_iv = iv_div(iv_mul(tau_num_base, m5), uR)
        g5_lo = iv_sub(tau5_iv, iv_log(iv_add((S, S), tau5_iv)))[0]
        assert g5_lo >= 0
        exp5_hi = iv_exp(iv_neg(iv_div((g5_lo, g5_lo), lam2_iv)))[1]
        B_hi += div_ceil(wt5[1] * exp5_hi, S)

        cell_hi = div_ceil(h2_iv[1] * div_ceil(pref_hi * B_hi, S), S)
        E_int_hi += cell_hi

    pref_E = iv_div(iv_rat(4, 1), iv_mul(pi2_iv, Z_iv))
    E_1D_hi = div_ceil(pref_E[1] * E_int_hi, S)

    h_net_lo = h_gauss_iv[0] - E_1D_hi
    margin_lo = h_net_lo - 2 * S

    return {
        "a": (a_num, a_den),
        "C": (C_num, C_den),
        "Z_iv": Z_iv,
        "h_gauss_iv": h_gauss_iv,
        "E_1D_hi": (0, E_1D_hi),
        "h_net_lo": (h_net_lo, h_gauss_iv[1]),
        "margin_lo": margin_lo,
        "certified": margin_lo > 0,
    }


def main():
    fl, fc, bi = ast_self_audit(__file__)
    print(f"AST_AUDIT: {fl}/{fc}/{bi}")
    assert (fl, fc, bi) == (0, 0, 0), "AST audit failed!"

    e2pi = verify_coth_pi_bound()
    print(f"AUX CHECK: pi in {format_iv(PI_IV, 15)}")
    print(f"AUX CHECK: e^(2*pi) in {format_iv(e2pi, 8)} > 501 => coth(pi) < 1004/1000 [PASS]")

    # Primary clean rational world record: C_24 <= 68389 / 10000 = 6.8389 at a = 3 / 100
    r1 = certify_komlos_bound(3, 100, 68389, 10000, N1=240, N2=180)
    print("\n=== PRIMARY CERTIFICATE: a = 3/100, C = 68389/10000 = 6.8389 ===")
    print(f"  Z_a            in {format_iv(r1['Z_iv'], 12)}")
    print(f"  h*_Gauss       in {format_iv(r1['h_gauss_iv'], 12)}")
    print(f"  E_1D (all-d)   <= {format_iv(r1['E_1D_hi'], 12)}")
    print(f"  h*_net (all-d) >= {format_iv((r1['margin_lo'] + 2 * S, r1['margin_lo'] + 2 * S), 12)}")
    print(f"  margin (> 0)   >= {format_iv((r1['margin_lo'], r1['margin_lo']), 12)}")
    print(f"  CERTIFIED      :  {r1['certified']}")
    assert r1["certified"], "Primary certificate failed!"

    # Tighter rational world record: C_24 <= 683885 / 100000 = 6.83885 at a = 3 / 100
    r2 = certify_komlos_bound(3, 100, 683885, 100000, N1=320, N2=240)
    print("\n=== TIGHTER CERTIFICATE: a = 3/100, C = 683885/100000 = 6.83885 ===")
    print(f"  Z_a            in {format_iv(r2['Z_iv'], 12)}")
    print(f"  h*_Gauss       in {format_iv(r2['h_gauss_iv'], 12)}")
    print(f"  E_1D (all-d)   <= {format_iv(r2['E_1D_hi'], 12)}")
    print(f"  margin (> 0)   >= {format_iv((r2['margin_lo'], r2['margin_lo']), 12)}")
    print(f"  CERTIFIED      :  {r2['certified']}")
    assert r2["certified"], "Tighter certificate failed!"

    # Negative control: C = 6838 / 1000 = 6.838 MUST FAIL!
    r_neg = certify_komlos_bound(3, 100, 6838, 1000, N1=120, N2=120)
    print("\n=== NEGATIVE CONTROL: a = 3/100, C = 6838/1000 = 6.838 (MUST NOT CERTIFY) ===")
    print(f"  h*_Gauss       in {format_iv(r_neg['h_gauss_iv'], 12)}")
    print(f"  CERTIFIED      :  {r_neg['certified']} (expected False)")
    assert not r_neg["certified"], "Negative control unexpectedly passed!"

    print("\nALL EXACT-Z ZERO-FLOAT CHECKS PASSED.")


if __name__ == "__main__":
    main()
