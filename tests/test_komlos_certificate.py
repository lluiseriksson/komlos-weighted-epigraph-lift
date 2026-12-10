"""
Adversarial verification test suite for Komlos Discrepancy Constant C_24 <= 683885/100000.
Tests zero-float AST audit, independent high-precision quadrature, finite-dimension
Fourier overlap verification (d = 1, 2, 3, 5, 10, 50), concrete convex epigraph lift
monotonicity O_T >= O_C, Chebyshev first-variation positivity, and negative controls.
"""

import math
import os
import sys
import numpy as np
import pytest

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
import verify_komlos_exact as vke


def test_ast_zero_float_audit():
    fl, fc, bi = vke.ast_self_audit(vke.__file__)
    assert (fl, fc, bi) == (0, 0, 0), f"AST audit failed: {(fl, fc, bi)}"


def test_pi_and_coth_pi_enclosures():
    import mpmath
    mpmath.mp.dps = 60
    pi_true = mpmath.pi
    e2pi_true = mpmath.exp(2 * mpmath.pi)
    assert mpmath.mpf(vke.PI_IV[0]) / vke.S <= pi_true <= mpmath.mpf(vke.PI_IV[1]) / vke.S
    assert (vke.PI_IV[1] - vke.PI_IV[0]) / vke.S < 1e-35
    e2pi = vke.verify_coth_pi_bound()
    assert mpmath.mpf(e2pi[0]) / vke.S <= e2pi_true <= mpmath.mpf(e2pi[1]) / vke.S
    assert 1.0 / math.tanh(math.pi) < 1.004


def test_primary_and_tighter_certificates():
    r1 = vke.certify_komlos_bound(3, 100, 68389, 10000, N1=240, N2=180)
    assert r1["certified"] is True
    assert r1["margin_lo"] > 0

    r2 = vke.certify_komlos_bound(3, 100, 683885, 100000, N1=320, N2=240)
    assert r2["certified"] is True
    assert r2["margin_lo"] > 0


def test_negative_controls_rejected():
    # Below the 1D threshold at a = 3/100 (6.838813...) MUST fail
    r_bad = vke.certify_komlos_bound(3, 100, 6838, 1000, N1=120, N2=120)
    assert r_bad["certified"] is False
    assert r_bad["margin_lo"] < 0

    # Even right below 6.83880 MUST fail
    r_bad2 = vke.certify_komlos_bound(3, 100, 68387, 10000, N1=160, N2=160)
    assert r_bad2["certified"] is False


def test_independent_float_quadrature_cross_check():
    from scipy.special import erf
    a = 0.03
    C = 6.8389
    gx, gw = np.polynomial.legendre.leggauss(128)
    s, ws = 3.0 * gx, 3.0 * gw
    Z = float(np.sum(ws * np.exp(-a * s * s)))
    ap = math.pi / (2.0 * C) + a * C / math.pi
    am = math.pi / (2.0 * C) - a * C / math.pi
    Phi = lambda x: 0.5 * (1.0 + erf(x / math.sqrt(2.0)))
    G = lambda u: u * Phi(u) + np.exp(-0.5 * u * u) / math.sqrt(2.0 * math.pi)
    h1 = (2.0 / (ap * Z)) * float(np.sum(ws * np.exp(-a * s * s) * (G((-ap + am) * s) - G(-3.0 * ap + am * s))))

    r1 = vke.certify_komlos_bound(3, 100, 68389, 10000, N1=240, N2=180)
    assert r1["Z_iv"][0] / vke.S <= Z <= r1["Z_iv"][1] / vke.S
    assert r1["h_gauss_iv"][0] / vke.S <= h1 <= r1["h_gauss_iv"][1] / vke.S


def test_exact_1d_matches_2d_triangle_integral():
    from scipy.special import erf
    a = 0.03
    C = 6.8389
    gx, gw = np.polynomial.legendre.leggauss(48)
    U, V = np.meshgrid(gx, gx, indexing="ij")
    WU, WV = np.meshgrid(gw, gw, indexing="ij")
    S1 = (3.0 * U).ravel()
    T = ((3.0 - 3.0 * U) * 0.5 * (V + 1.0)).ravel()
    S2 = S1 + T
    W_tri = (WU * WV * 3.0 * (3.0 - 3.0 * U) * 0.5).ravel()

    gx1, gw1 = np.polynomial.legendre.leggauss(96)
    s1, ws1 = 3.0 * gx1, 3.0 * gw1
    Z = float(np.sum(ws1 * np.exp(-a * s1 * s1)))
    w1 = np.exp(-a * S1 * S1) / Z
    w2 = np.exp(-a * S2 * S2) / Z
    d = math.pi * T / C
    lr = np.log(w1 / w2)
    h2d = float(np.sum(W_tri * (
        w1 * 0.5 * (1.0 + erf((-0.5 * d - lr / d) / math.sqrt(2.0))) +
        w2 * 0.5 * (1.0 + erf((-0.5 * d + lr / d) / math.sqrt(2.0)))
    )))
    r1 = vke.certify_komlos_bound(3, 100, 68389, 10000, N1=240, N2=180)
    assert r1["h_gauss_iv"][0] / vke.S <= h2d <= r1["h_gauss_iv"][1] / vke.S


def _A_delta_exact(delta, b):
    if delta <= 0.0:
        return 1.0
    if b < 1e-7:
        return (1.0 - delta / math.pi) * math.cos(delta) + math.sin(delta) / math.pi
    e1 = math.exp(-b * delta)
    e2 = math.exp(-b * (2.0 * math.pi - delta))
    e3 = math.exp(-2.0 * math.pi * b)
    return (math.cos(delta) * (e1 - e2) + b * math.sin(delta) * (e1 + e2)) / (1.0 - e3)


def test_elementary_upper_bound_on_A_delta():
    """Verify our 4-line elementary upper bound A_delta(xi) <= exp(-(1+b^2)*delta^2*psi(lam*b*delta))."""
    lam = 1.004
    for b in [2.0, 4.0, 10.0, 25.0, 60.0]:
        for delta in [0.02, 0.1, 0.3, 0.7, 1.1, math.pi / 2.0]:
            A_ex = _A_delta_exact(delta, b)
            t = lam * b * delta
            psi = (t - math.log1p(t)) / (t * t)
            A_ub = math.exp(-(1.0 + b * b) * delta * delta * psi)
            A_lb = math.exp(-0.5 * (1.0 + b * b) * delta * delta)
            assert A_lb <= A_ex + 1e-12
            assert A_ex <= A_ub + 1e-12


def test_all_dimension_unequal_weight_overlap_bound():
    """Verify Theorem 1.2 numerically across d = 1, 2, 3, 5, 10, 50 and random directions h."""
    from scipy.special import erf
    lam = 1.004
    rng = np.random.default_rng(2026)
    xis = np.linspace(0.0, 40.0, 4001)
    bs = 2.0 * xis
    for d_dim in [1, 2, 3, 5, 10, 50]:
        for ratio in [1.0, 1.1, 1.25, 1.31]:
            kappa = math.log(ratio)
            for r in [0.15, 0.4, 0.8, 1.2]:
                # Random unit vector u in R^d
                u = rng.normal(size=d_dim)
                u /= np.linalg.norm(u)
                deltas = r * np.abs(u)
                if np.max(deltas) > math.pi / 2.0:
                    continue
                # Exact Fourier integral of prod_j A_{delta_j}(xi)
                prod_A = np.ones_like(xis)
                for dj in deltas:
                    if dj > 0:
                        col = np.array([_A_delta_exact(float(dj), float(b)) for b in bs])
                        prod_A *= col
                exact_ov = (math.sqrt(ratio) / math.pi) * float(
                    np.trapezoid(np.cos(xis * kappa) / (xis * xis + 0.25) * prod_A, xis)
                )
                # Gaussian main term minus our elementary defect bound
                d_g = 2.0 * r
                gauss_ov = (
                    ratio * 0.5 * (1.0 + erf((-0.5 * d_g - kappa / d_g) / math.sqrt(2.0))) +
                    1.0 * 0.5 * (1.0 + erf((-0.5 * d_g + kappa / d_g) / math.sqrt(2.0)))
                )
                if kappa > 1e-12:
                    xi0 = math.pi / (2.0 * kappa)
                    mults = [1.0, 1.08, 1.18, 1.30, 1.45, 1.65, 1.90, 2.20, 2.55, 3.0]
                    B = 0.0
                    for k in range(len(mults) - 1):
                        u_xi = mults[k] * xi0
                        v_xi = mults[k + 1] * xi0
                        t_arg = 2.0 * lam * u_xi * r
                        U_val = math.exp(-(t_arg - math.log1p(t_arg)) / (lam * lam))
                        B += U_val * (1.0 / u_xi - 1.0 / v_xi)
                    t5 = 10.0 * lam * xi0 * r
                    B += math.exp(-(t5 - math.log1p(t5)) / (lam * lam)) / (5.0 * xi0)
                    defect = math.sqrt(ratio) / math.pi * B
                else:
                    defect = 0.0
                lb = gauss_ov - defect
                assert exact_ov >= lb - 1e-5, (
                    f"Bound violated for d={d_dim}, ratio={ratio}, r={r}: exact={exact_ov} < lb={lb}"
                )


def test_concrete_convex_epigraph_lift_monotonicity():
    """Directly verify Theorem 1.1 lift identities and O_T >= O_C on a concrete 1D density."""
    # Take p(x) = (1/C) cos^2(pi x / (2C)) on (-C, C), u = 1.0, v = 0.7, w(s) ~ exp(-0.03 s^2) on (-3, 3)
    C = 6.8389
    a = 0.03
    xs = np.linspace(-C - 3.5, C + 3.5, 600)
    ss = np.linspace(-3.0, 3.0, 121)
    w_s = np.exp(-a * ss * ss)
    w_s /= float(np.trapezoid(w_s, ss))

    # For discrete z grid z in [-2, 12], evaluate ell(x, z) = |{s in (-3,3) : z + log w(s) > -log p(x + s*u)}|
    zs = np.linspace(-2.0, 10.0, 240)
    dz = zs[1] - zs[0]
    ez = np.exp(-zs)

    def p_val(x_arr):
        return np.where(np.abs(x_arr) < C, (1.0 / C) * np.cos(math.pi * x_arr / (2.0 * C)) ** 2, 0.0)

    # Check measure preservation: int ell(x, z) e^{-z} dx dz == 1.0
    # Vectorized over x, s: p(x + s) * w(s) > e^{-z}
    X_xs = xs[:, None] + ss[None, :]  # (nx, ns)
    pw = p_val(X_xs) * w_s[None, :]   # (nx, ns)
    # For each (x, z), ell(x, z) = int_{-3}^3 1(pw > e^{-z}) ds
    # Total measure = int_x int_s int_{-log pw}^infty e^{-z} dz ds dx = int_x int_s pw ds dx = 1!
    tot_meas = float(np.trapezoid(np.trapezoid(pw, ss, axis=1), xs))
    assert abs(tot_meas - 1.0) < 1e-3

    # Check monotonicity O_T(w1, w2; v) >= O_C(w1, w2; v) for w1 = 1.2, w2 = 0.9, v = 0.7!
    w1, w2, v = 1.2, 0.9, 0.7
    O_C = float(np.trapezoid(np.minimum(w1 * p_val(xs), w2 * p_val(xs + v)), xs))
    # Compute ell(x, z + log w1) and ell(x + v, z + log w2) on (x, z) grid:
    # Note: (x + s, z + log w1 + log w(s)) in C_0 <=> w1 * w(s) * p(x + s) > e^{-z}!
    pw1 = w1 * pw
    pw2 = w2 * p_val(xs[:, None] + v + ss[None, :]) * w_s[None, :]
    # Compute int_z min(ell1(x, z), ell2(x, z)) e^{-z} dz for each x via change of var t = e^{-z} in (0, max_pw]!
    t_max = max(float(pw1.max()), float(pw2.max()))
    ts = np.linspace(0.0, t_max, 250)
    ell1 = np.trapezoid((pw1[:, :, None] > ts[None, None, :]).astype(float), ss, axis=1)  # (nx, nt)
    ell2 = np.trapezoid((pw2[:, :, None] > ts[None, None, :]).astype(float), ss, axis=1)  # (nx, nt)
    O_T = float(np.trapezoid(np.trapezoid(np.minimum(ell1, ell2), ts, axis=1), xs))
    assert O_T >= O_C - 2e-3, f"Monotonicity violated: O_T={O_T} < O_C={O_C}"
    assert O_T > O_C, f"Expected strict gain O_T > O_C, got O_T={O_T}, O_C={O_C}"


def test_chebyshev_first_variation_positive():
    from scipy.special import erf
    C_AS = 6.9012574015218368
    gx, gw = np.polynomial.legendre.leggauss(96)
    s, ws = 3.0 * gx, 3.0 * gw
    Phi = lambda x: 0.5 * (1.0 + erf(x / math.sqrt(2.0)))
    # Overlap potential V_C(s) = int_{-3}^3 Phi(-pi*|s - s'|/(2*C)) ds'
    V = np.array([float(np.sum(ws * Phi(-math.pi * np.abs(si - s) / (2.0 * C_AS)))) for si in s])
    # Verify V(s) is strictly decreasing in |s| on [0, 3]
    pos_mask = s >= 0
    V_pos = V[pos_mask]
    assert np.all(np.diff(V_pos) < 0)
    # First variation for eta(s) = (3 - s^2) / 6 (zero mean on [-3, 3])
    eta = (3.0 - s * s) / 6.0
    assert abs(float(np.sum(ws * eta))) < 1e-12
    d1 = float(np.sum(ws * eta * V))
    assert d1 > 0.508
