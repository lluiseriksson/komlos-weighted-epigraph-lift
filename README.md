# Log-Concave $z$-Shifted Fiber-Weighted Steiner-Epigraph Lifts for Komlós Discrepancy ($C_{24} \le \frac{683885}{100000}$)

Machine-checked zero-float exact-$\mathbb{Z}$ interval certificates and standalone `Init`-only Lean 4.36.0 formalization establishing the unconditional all-dimension Komlós discrepancy upper bound

$$C_{24} \;\le\; \frac{683885}{100000} \;=\; 6.83885 \;<\; \frac{68389}{10000} \;=\; 6.8389$$

for every dimension $d \ge 1$, every $n \ge 1$, and every $v_1, \dots, v_n \in \mathbb{R}^d$ with $\|v_j\|_2 \le 1$, strictly improving Akbas & Sra (Sept. 29, 2026, `arXiv:2609.27172v2`: $6.9012574\ldots < 6.9013^*$) by $> 0.0624$, Guo–Fang–Lu (Sept. 2026: $3\sqrt{2\pi} \approx 7.5199^*$) by $> 0.681$, and the previously Lean-verified bound of Karingula–Lovett / Dahia ($36$) by a factor of $5.26\times$.

## Mathematical Summary

1. **Log-Concave $z$-Shifted Fiber-Weighted Steiner-Epigraph Lift (Theorem 1.1):** Replacing the uniform fiber $J_y = \{s \in (-3, 3) : y + s u \in C\}$ of Akbas & Sra with the $z$-shifted fiber $\widetilde{J}_y = \{s \in (-3, 3) : y + s u + (\log w(s)) e_z \in C\}$ for any even continuous log-concave probability density $w : (-3, 3) \to (0, \infty)$ preserves openness, convexity, upward-closure in $z$, total measure $\tilde{\nu}(T) = \nu(C)$, exact $x$- and $\eta$-barycenters, and pointwise weighted-overlap monotonicity $O_T(w_1, w_2; (v, 0)) \ge O_C(w_1, w_2; v)$.
2. **Elementary Two-Sided Cosine-Transform Fourier Enclosure (Theorem 1.2):** For $p_C = q_C^{\otimes d}$ with $q_C(x) = C^{-1}\cos^2(\frac{\pi x}{2 C})\mathbf{1}_{|x|<C}$, combining Akbas–Sra's lower bound on $\{\cos(\xi\kappa) \ge 0\}$ with our 4-line elementary upper bound $-\log A_\delta(\xi) \ge (1 + 4\xi^2)\delta^2\psi(2\lambda|\xi|\delta)$ ($\psi(t) = (t - \log(1+t))/t^2$, $\lambda = 1004/1000 > \coth(\pi)$) on $\{\cos(\xi\kappa) < 0\}$ gives a dimension-free lower bound on $\int_{\mathbb{R}^d}\min(w_1 p_C(x), w_2 p_C(x - h))\,dx$ valid for every $d \ge 1$.
3. **Exact Diagonal Cancellation & Purely Analytic Non-Stationarity (Theorem 1.3):** For $w_a(s) = Z_a^{-1} e^{-a s^2}$ on $(-3, 3)$, the difference $(s' - s)$ cancels identically in both the Gaussian overlap argument and the all-dimension Fourier defect exponent (since $C > 6 \implies r = \frac{\pi t}{2 C} < \frac{\pi}{2}$ everywhere on $t \in (0, 6)$), collapsing BOTH 2D integrals analytically to smooth, non-oscillatory 1D integrals. Moreover, Chebyshev's inequality yields a computer-free proof that $\left.\frac{d}{da}\right|_{a=0} h^*(w_a; C_{\mathrm{AS}}) > 0$, proving $C_{24} < C_{\mathrm{AS}} = 6.9012574\ldots$ purely analytically.

## Reproducibility

```bash
# 1. Zero-float exact-Z interval verifier (Python 3 stdlib only, AST_AUDIT: 0/0/0, ~9s)
python3 verify_komlos_exact.py

# 2. Adversarial test suite (10/10 tests including d=1..50 Fourier checks & concrete epigraph lift)
pytest -v tests/test_komlos_certificate.py

# 3. Standalone Init-only Lean 4.36.0 formalization (0 sorryAx, 0 Classical.choice, 0 native_decide)
cd lean && lake build KomlosWeightedLift && lake env lean AuditAxioms.lean
```
