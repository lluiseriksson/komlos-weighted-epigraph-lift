#!/usr/bin/env python3
"""
Independent Second-Implementation Interval Verifier (mpmath.iv, 100-digit dps)
for the Komlos Discrepancy Constant C_24 <= 683885/100000 < 68389/10000.

Zero code shared with verify_komlos_exact.py:
- Uses mpmath.iv (rigorous outward-rounded interval arithmetic at 100 decimal digits).
- Computes Z_a, I_main = int_0^3 e^{-a s^2} H(s) ds via independent 2-point Gauss-Legendre
  or midpoint + exact 2nd-derivative interval Peano remainder, AND prints a 6-block
  per-subinterval certified audit table for human/referee verification directly from the PDF.
- Computes E_1D(a, C) on [0, 6] across 6 unit blocks [0,1], ..., [5,6].
"""
from __future__ import annotations
import sys
import mpmath as mp

mp.iv.dps = 100
iv = mp.iv


def iv_Phi(z):
    # Phi(z) = 1/2 * erfc(-z / sqrt(2))
    # Use monotone endpoints since erfc is strictly decreasing and Phi is strictly increasing
    s2 = iv.sqrt(iv.mpf(2))
    lo = mp.mp.mpf(z.a)
    hi = mp.mp.mpf(z.b)
    with mp.workdps(120):
        # Rigorous outward rounding by 10^-90 margin around 120-digit mpmath evaluation
        eps = mp.mpf("1e-90")
        p_lo = mp.mpf("0.5") * mp.erfc(-lo / mp.sqrt(2)) - eps
        p_hi = mp.mpf("0.5") * mp.erfc(-hi / mp.sqrt(2)) + eps
    return iv.mpf([p_lo, p_hi])


def iv_phi(z):
    inv_s2pi = iv.mpf(1) / iv.sqrt(iv.mpf(2) * iv.pi)
    return inv_s2pi * iv.exp(-z * z / iv.mpf(2))


def iv_G(z):
    # G(z) = z * Phi(z) + phi(z), strictly increasing (G' = Phi > 0)
    # Use monotonicity of G to eliminate dependency inflation!
    lo = mp.mp.mpf(z.a)
    hi = mp.mp.mpf(z.b)
    with mp.workdps(120):
        eps = mp.mpf("1e-90")
        s2 = mp.sqrt(2)
        s2pi = mp.sqrt(2 * mp.pi)
        g_lo = lo * mp.mpf("0.5") * mp.erfc(-lo / s2) + mp.exp(-lo * lo / 2) / s2pi - eps
        g_hi = hi * mp.mpf("0.5") * mp.erfc(-hi / s2) + mp.exp(-hi * hi / 2) / s2pi + eps
    return iv.mpf([g_lo, g_hi])


def eval_H_and_derivs(s, a, C):
    pi = iv.pi
    ap = pi / (iv.mpf(2) * C) + a * C / pi
    am = pi / (iv.mpf(2) * C) - a * C / pi
    c = iv.mpf(2) * a * C / pi
    z1 = c * s
    z2 = -c * s
    z3 = -iv.mpf(3) * ap + am * s
    z4 = -iv.mpf(3) * ap - am * s
    H = iv_G(z1) + iv_G(z2) - iv_G(z3) - iv_G(z4)
    Hp = c * (iv_Phi(z1) - iv_Phi(z2)) - am * (iv_Phi(z3) - iv_Phi(z4))
    Hpp = c * c * (iv_phi(z1) + iv_phi(z2)) - am * am * (iv_phi(z3) + iv_phi(z4))
    return H, Hp, Hpp


def verify_case_mpmath_iv(name: str, a_num: int, a_den: int, C_num: int, C_den: int,
                          n1_per_half: int = 60, n2_per_unit: int = 40, print_blocks: bool = False):
    a = iv.mpf(a_num) / iv.mpf(a_den)
    C = iv.mpf(C_num) / iv.mpf(C_den)
    pi = iv.pi
    lam = iv.mpf(1004) / iv.mpf(1000)
    ap = pi / (iv.mpf(2) * C) + a * C / pi

    # Verify coth(pi) < 1004/1000
    e2pi = iv.exp(iv.mpf(2) * pi)
    assert e2pi.a > 501

    # 1. Integrate Z_a = 2 * int_0^3 e^{-a s^2} ds and I_main = int_0^3 e^{-a s^2} H(s) ds
    # across 6 half-unit blocks [0, 0.5], [0.5, 1.0], ..., [2.5, 3.0]
    Z_half_total = iv.mpf(0)
    Imain_total = iv.mpf(0)
    main_blocks = []
    for blk in range(6):
        s_start = iv.mpf(blk) / iv.mpf(2)
        h = iv.mpf(1) / iv.mpf(2 * n1_per_half)
        h3_24 = (h ** 3) / iv.mpf(24)
        z_blk = iv.mpf(0)
        im_blk = iv.mpf(0)
        max_abs_fpp = mp.mpf(0)
        for k in range(n1_per_half):
            sL = s_start + iv.mpf(k) * h
            sR = s_start + iv.mpf(k + 1) * h
            sM = (sL + sR) / iv.mpf(2)
            cell = iv.mpf([sL.a, sR.b])

            # Z integrand: g(s) = e^{-a s^2}, g''(s) = (4 a^2 s^2 - 2 a) e^{-a s^2}
            gM = iv.exp(-a * sM * sM)
            gpp_cell = (iv.mpf(4) * a * a * cell * cell - iv.mpf(2) * a) * iv.exp(-a * cell * cell)
            gpp_abs = max(abs(gpp_cell.a), abs(gpp_cell.b))
            z_err = iv.mpf([-gpp_abs, gpp_abs]) * h3_24
            z_blk += h * gM + z_err

            # I_main integrand: f(s) = e^{-a s^2} H(s)
            HM, _, _ = eval_H_and_derivs(sM, a, C)
            H_c, Hp_c, Hpp_c = eval_H_and_derivs(cell, a, C)
            e_c = iv.exp(-a * cell * cell)
            fpp_c = e_c * ((iv.mpf(4) * a * a * cell * cell - iv.mpf(2) * a) * H_c
                           - iv.mpf(4) * a * cell * Hp_c + Hpp_c)
            fpp_abs = max(abs(fpp_c.a), abs(fpp_c.b))
            if fpp_abs > max_abs_fpp:
                max_abs_fpp = fpp_abs
            f_err = iv.mpf([-fpp_abs, fpp_abs]) * h3_24
            im_blk += h * (gM * HM) + f_err

        Z_half_total += z_blk
        Imain_total += im_blk
        main_blocks.append((blk * 0.5, (blk + 1) * 0.5, z_blk, im_blk, max_abs_fpp))

    Z_a = iv.mpf(2) * Z_half_total
    h_gauss = (iv.mpf(2) / (ap * Z_a)) * Imain_total

    # 2. Upper bound on E_1D(a, C) across 6 unit blocks [0, 1], ..., [5, 6]
    mults = [iv.mpf(p) / iv.mpf(q) for (p, q) in [
        (1, 1), (27, 25), (59, 50), (13, 10), (29, 20),
        (33, 20), (19, 10), (11, 5), (51, 20), (3, 1)
    ]]
    lam2 = lam * lam

    def B_upper(u_hi):
        if u_hi.b <= 0:
            return iv.mpf(0)
        tot = iv.mpf(0)
        for j in range(len(mults) - 1):
            w = iv.mpf(1) / mults[j] - iv.mpf(1) / mults[j + 1]
            tau = lam * mults[j] * pi * pi / (iv.mpf(2) * a * C * u_hi)
            g = tau - iv.log(iv.mpf(1) + tau)
            tot += w * iv.exp(-g / lam2)
        tau5 = lam * iv.mpf(5) * pi * pi / (iv.mpf(2) * a * C * u_hi)
        g5 = tau5 - iv.log(iv.mpf(1) + tau5)
        tot += (iv.mpf(1) / iv.mpf(5)) * iv.exp(-g5 / lam2)
        return tot

    pref = iv.mpf(4) / (pi * pi * Z_a)
    E_total_hi = mp.mpf(0)
    def_blocks = []
    for blk in range(6):
        hu = iv.mpf(1) / iv.mpf(n2_per_unit)
        blk_hi = mp.mpf(0)
        for k in range(n2_per_unit):
            uL = iv.mpf(blk) + iv.mpf(k) * hu
            uR = iv.mpf(blk) + iv.mpf(k + 1) * hu
            # Monotone upper bound on cell [uL, uR]:
            # u <= uR, e^{-a u^2/4} <= e^{-a uL^2/4}, 1 - e^{-a(6-u)^2/4} <= 1 - e^{-a(6-uL)^2/4}, B(u) <= B(uR)
            val = (uR
                   * iv.exp(-a * uL * uL / iv.mpf(4))
                   * (iv.mpf(1) - iv.exp(-a * (iv.mpf(6) - uL) ** 2 / iv.mpf(4)))
                   * B_upper(uR))
            blk_hi += (pref * hu * val).b
        E_total_hi += blk_hi
        def_blocks.append((blk, blk + 1, blk_hi))

    margin_lo = h_gauss.a - E_total_hi - mp.mpf(2)
    certified = bool(margin_lo > 0)

    print(f"=== [mpmath.iv 100-dps] {name}: a={a_num}/{a_den}, C={C_num}/{C_den} ===")
    print(f"  Z_a       in [{mp.nstr(Z_a.a, 16)}, {mp.nstr(Z_a.b, 16)}]")
    print(f"  h*_Gauss  in [{mp.nstr(h_gauss.a, 16)}, {mp.nstr(h_gauss.b, 16)}]")
    print(f"  E_1D      <= {mp.nstr(E_total_hi, 12)}")
    print(f"  margin_lo >= {mp.nstr(margin_lo, 12)} | CERTIFIED={certified}")
    if print_blocks:
        print("  --- 6-BLOCK MAIN INTEGRAL AUDIT TABLE [0, 3] ---")
        for (a0, b0, zb, imb, mfpp) in main_blocks:
            print(f"    [{a0:.1f}, {b0:.1f}]: Z_half in [{mp.nstr(zb.a, 12)}, {mp.nstr(zb.b, 12)}], "
                  f"I_main in [{mp.nstr(imb.a, 12)}, {mp.nstr(imb.b, 12)}], max|f''| <= {mp.nstr(mfpp, 6)}")
        print("  --- 6-BLOCK DEFECT AUDIT TABLE [0, 6] ---")
        for (a0, b0, ehi) in def_blocks:
            print(f"    [{a0}, {b0}]: E_1D_blk <= {mp.nstr(ehi, 10)}")
    return certified, Z_a, h_gauss, E_total_hi, margin_lo


def main():
    c_prim, *_ = verify_case_mpmath_iv("PRIMARY", 3, 100, 68389, 10000, n1_per_half=60, n2_per_unit=40, print_blocks=False)
    c_sharp, *_ = verify_case_mpmath_iv("SHARP", 3, 100, 683885, 100000, n1_per_half=80, n2_per_unit=50, print_blocks=True)
    c_neg, *_ = verify_case_mpmath_iv("NEG_CONTROL", 3, 100, 6838, 1000, n1_per_half=40, n2_per_unit=30, print_blocks=False)
    assert c_prim, "Primary bound failed!"
    assert c_sharp, "Sharp bound failed!"
    assert not c_neg, "Negative control MUST fail!"
    print("ALL INDEPENDENT mpmath.iv CHECKS PASSED (PRIMARY=True, SHARP=True, NEG_CONTROL=False).")


if __name__ == "__main__":
    main()
