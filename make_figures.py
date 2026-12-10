#!/usr/bin/env python3
"""
Generate 4 publication-grade vector PDF figures for the Komlos Discrepancy C_24 monograph.
Run on ovh-compute with OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1.
"""

import math
import os
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from scipy.special import erf

os.makedirs("figures", exist_ok=True)
plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10,
    "axes.labelsize": 10.5,
    "axes.titlesize": 11,
    "legend.fontsize": 9,
    "figure.dpi": 300,
})

C_AS = 6.9012574015218368
LAM = 1.004
Phi = lambda x: 0.5 * (1.0 + erf(x / math.sqrt(2.0)))
phi_pdf = lambda x: np.exp(-0.5 * x * x) / math.sqrt(2.0 * math.pi)
G_ant = lambda u: u * Phi(u) + phi_pdf(u)

gx1, gw1 = np.polynomial.legendre.leggauss(96)
s1, ws1 = 3.0 * gx1, 3.0 * gw1
u2, wu2 = 3.0 * (gx1 + 1.0), 3.0 * gw1


def eval_h_and_defect(a, C):
    ap = math.pi / (2.0 * C) + a * C / math.pi
    am = math.pi / (2.0 * C) - a * C / math.pi
    w_raw = np.exp(-a * s1 * s1)
    Z = float(np.sum(ws1 * w_raw))
    h1 = (2.0 / (ap * Z)) * float(np.sum(ws1 * w_raw * (G_ant((-ap + am) * s1) - G_ant(-3.0 * ap + am * s1))))
    if a <= 1e-12:
        return h1, 0.0, Z
    mults = [1.0, 1.08, 1.18, 1.30, 1.45, 1.65, 1.90, 2.20, 2.55, 3.0]
    B = np.zeros_like(u2)
    for k in range(len(mults) - 1):
        tau = LAM * mults[k] * (math.pi ** 2) / (2.0 * a * C * u2)
        B += (1.0 / mults[k] - 1.0 / mults[k + 1]) * np.exp(-(tau - np.log1p(tau)) / (LAM ** 2))
    tau5 = LAM * 5.0 * (math.pi ** 2) / (2.0 * a * C * u2)
    B += 0.2 * np.exp(-(tau5 - np.log1p(tau5)) / (LAM ** 2))
    e1 = (4.0 / (math.pi ** 2 * Z)) * float(
        np.sum(wu2 * u2 * np.exp(-0.25 * a * u2 * u2) * (1.0 - np.exp(-0.25 * a * (6.0 - u2) ** 2)) * B)
    )
    return h1, e1, Z


def solve_C(a, include_defect=True):
    lo, hi = 6.80, 7.05
    for _ in range(42):
        mid = 0.5 * (lo + hi)
        h1, e1, _ = eval_h_and_defect(a, mid)
        val = h1 - (e1 if include_defect else 0.0)
        if val >= 2.0:
            hi = mid
        else:
            lo = mid
    return hi


# ---------------------------------------------------------------------------
# Figure 1: Komlos C(a) landscape vs Gaussian fiber parameter a in [0, 0.055]
# ---------------------------------------------------------------------------
a_vals = np.linspace(0.0, 0.055, 60)
C_gauss_vals = [solve_C(float(a), False) for a in a_vals]
C_alld_vals = [solve_C(float(a), True) for a in a_vals]

fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.0))
ax1.plot(a_vals, C_gauss_vals, "--", lw=1.8, color="#1f77b4", label=r"Gaussian $d\to\infty$ limit $C_{\mathrm{Gauss}}(a)$")
ax1.plot(a_vals, C_alld_vals, "-", lw=2.2, color="#d62728", label=r"Rigorous all-$d$ bound $C_{\mathrm{all}\text{-}d}(a)$")
ax1.axhline(C_AS, color="#555555", ls=":", lw=1.3, label=r"Akbas--Sra (2026): $6.90126^*$")
ax1.scatter([0.03], [6.83885], color="#2ca02c", s=55, zorder=5,
            label=r"Certified record: $a=3/100,\; C \leq 6.83885$")
ax1.set_xlabel(r"Gaussian fiber concentration parameter $a$")
ax1.set_ylabel(r"Komlós upper bound $C$")
ax1.set_title(r"(a) Fiber-weighted Komlós bound $C(a)$")
ax1.set_ylim(6.832, 6.912)
ax1.grid(True, alpha=0.25)
ax1.legend(loc="upper right", frameon=True)

# Right panel: Fiber density w_a(s) vs overlap potential V_C(s)
s_plot = np.linspace(-3.0, 3.0, 300)
w_unif = np.full_like(s_plot, 1.0 / 6.0)
Z03 = float(np.sum(ws1 * np.exp(-0.03 * s1 * s1)))
w_03 = np.exp(-0.03 * s_plot * s_plot) / Z03
V_plot = np.array([float(np.sum(ws1 * Phi(-math.pi * np.abs(si - s1) / (2.0 * C_AS)))) for si in s_plot])

ax2_r = ax2.twinx()
l1 = ax2.plot(s_plot, w_unif, ":", lw=1.6, color="#555555", label=r"Uniform $w_0(s) = 1/6$")
l2 = ax2.plot(s_plot, w_03, "-", lw=2.2, color="#d62728", label=r"Log-concave $w_{3/100}(s) = Z^{-1}e^{-0.03 s^2}$")
l3 = ax2_r.plot(s_plot, V_plot, "--", lw=1.8, color="#1f77b4", label=r"Overlap potential $V_{C_{\mathrm{AS}}}(s)$")
ax2.set_xlabel(r"Fiber coordinate $s \in (-3, 3)$")
ax2.set_ylabel(r"Fiber probability density $w(s)$", color="#d62728")
ax2_r.set_ylabel(r"Overlap potential $V_C(s)$", color="#1f77b4")
ax2.set_title(r"(b) Weight concentration aligned with $V_C(s)$")
ax2.grid(True, alpha=0.25)
lines = l1 + l2 + l3
labels = [ln.get_label() for ln in lines]
ax2.legend(lines, labels, loc="lower center", frameon=True)
plt.tight_layout()
plt.savefig("figures/fig1_komlos_landscape.pdf", bbox_inches="tight")
plt.close()

# ---------------------------------------------------------------------------
# Figure 2: Two-Sided Cosine-Transform Fourier Enclosure (Theorem 1.2)
# ---------------------------------------------------------------------------
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.0))
deltas = np.linspace(0.01, math.pi / 2.0, 200)
for b, col in [(2.0, "#1f77b4"), (6.0, "#2ca02c"), (15.0, "#d62728")]:
    A_ex = []
    A_ub = []
    A_lb = []
    for d in deltas:
        e1 = math.exp(-b * d)
        e2 = math.exp(-b * (2.0 * math.pi - d))
        e3 = math.exp(-2.0 * math.pi * b)
        A_ex.append((math.cos(d) * (e1 - e2) + b * math.sin(d) * (e1 + e2)) / (1.0 - e3))
        t = LAM * b * d
        psi = (t - math.log1p(t)) / (t * t)
        A_ub.append(math.exp(-(1.0 + b * b) * d * d * psi))
        A_lb.append(math.exp(-0.5 * (1.0 + b * b) * d * d))
    ax1.semilogy(deltas, A_ex, "-", lw=2.0, color=col, label=fr"Exact $A_\delta(\xi)$, $b={int(b)}$")
    ax1.semilogy(deltas, A_ub, "--", lw=1.3, color=col)
    ax1.semilogy(deltas, A_lb, ":", lw=1.3, color=col)
ax1.set_xlabel(r"Shift angle $\delta \in (0, \pi/2]$")
ax1.set_ylabel(r"Cosine transform $A_\delta(\xi)$ (log scale)")
ax1.set_title(r"(a) Two-sided bounds $L \leq A_\delta \leq U_{\mathrm{elem}}$")
ax1.set_ylim(1e-8, 1.3)
ax1.grid(True, alpha=0.25)
ax1.legend(loc="lower left", frameon=True)

# Right panel: 1D all-dimension defect integrand on u in (0, 6)
u_plot = np.linspace(0.05, 5.98, 300)
for a_v, col, lbl in [(0.02, "#1f77b4", r"$a=0.020$"), (0.03, "#d62728", r"$a=0.030$ (record)"), (0.04, "#2ca02c", r"$a=0.040$")]:
    Z_v = float(np.sum(ws1 * np.exp(-a_v * s1 * s1)))
    mults = [1.0, 1.08, 1.18, 1.30, 1.45, 1.65, 1.90, 2.20, 2.55, 3.0]
    B = np.zeros_like(u_plot)
    for k in range(len(mults) - 1):
        tau = LAM * mults[k] * (math.pi ** 2) / (2.0 * a_v * 6.8389 * u_plot)
        B += (1.0 / mults[k] - 1.0 / mults[k + 1]) * np.exp(-(tau - np.log1p(tau)) / (LAM ** 2))
    tau5 = LAM * 5.0 * (math.pi ** 2) / (2.0 * a_v * 6.8389 * u_plot)
    B += 0.2 * np.exp(-(tau5 - np.log1p(tau5)) / (LAM ** 2))
    dens = (4.0 / (math.pi ** 2 * Z_v)) * u_plot * np.exp(-0.25 * a_v * u_plot ** 2) * (1.0 - np.exp(-0.25 * a_v * (6.0 - u_plot) ** 2)) * B
    ax2.plot(u_plot, dens * 1e5, lw=2.0, color=col, label=lbl)
ax2.set_xlabel(r"Sum coordinate $u = |s_1 + s_2| \in (0, 6)$")
ax2.set_ylabel(r"1D defect integrand ($\times 10^{-5}$)")
ax2.set_title(r"(b) Collapsed 1D all-$d$ Fourier defect density")
ax2.grid(True, alpha=0.25)
ax2.legend(loc="upper left", frameon=True)
plt.tight_layout()
plt.savefig("figures/fig2_fourier_enclosure.pdf", bbox_inches="tight")
plt.close()

# ---------------------------------------------------------------------------
# Figure 3: Sharpness of R = 3 and Comparison Across Log-Concave Weight Classes
# ---------------------------------------------------------------------------
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.0))
R_vals = np.linspace(2.35, 4.2, 60)
C_unif_R = []
for R in R_vals:
    s0 = max(1.0, 0.5 * (R - 1.0))
    t_g = np.linspace(0.0, 2.0 * R, 601)
    lo, hi = 4.0, 16.0
    for _ in range(38):
        mid = 0.5 * (lo + hi)
        O_g = 1.0 - erf(math.pi * t_g / (2.0 * math.sqrt(2.0) * mid))
        M = float(np.trapezoid((2.0 * R - t_g) * O_g, t_g)) / (4.0 * R)
        if M >= s0:
            hi = mid
        else:
            lo = mid
    C_unif_R.append(hi)

ax1.plot(R_vals, C_unif_R, "-", lw=2.2, color="#1f77b4", label=r"Uniform lift $C_{\mathrm{unif}}(R)$")
ax1.axvline(3.0, color="#d62728", ls="--", lw=1.4, label=r"Unique kink optimum $R = 3$")
ax1.scatter([3.0], [C_AS], color="#555555", s=45, zorder=5)
ax1.scatter([3.0], [6.83885], color="#d62728", s=65, marker="*", zorder=6, label=r"Weighted lift ($R=3$): $6.83885$")
ax1.set_xlabel(r"Fiber half-width $R$")
ax1.set_ylabel(r"Komlós upper bound $C$")
ax1.set_title(r"(a) Sharpness of $R = 3$ (kink at $2 = R - 1$)")
ax1.set_ylim(6.6, 13.5)
ax1.grid(True, alpha=0.25)
ax1.legend(loc="upper right", frameon=True)

# Right panel: Comparison across weight classes on (-3, 3)
classes = ["Uniform\n(AS 2026)", "Laplace\n$e^{-c|s|}$", "Gaussian\n(all-$d$ cert.)", "Gaussian\n($d\\to\\infty$)", "12-seg.\nspline"]
vals = [6.901257, 6.844526, 6.838850, 6.838324, 6.838272]
colors = ["#7f7f7f", "#ff7f0e", "#d62728", "#1f77b4", "#2ca02c"]
bars = ax2.bar(classes, [v - 6.83 for v in vals], bottom=6.83, color=colors, edgecolor="black", lw=0.7, width=0.58)
for b_rect, v in zip(bars, vals):
    ax2.text(b_rect.get_x() + b_rect.get_width() / 2.0, v + 0.0018, f"{v:.5f}", ha="center", va="bottom", fontsize=8.5)
ax2.set_ylabel(r"Komlós constant bound $C$")
ax2.set_title(r"(b) Weight-class saturation on $(-3, 3)$")
ax2.set_ylim(6.83, 6.915)
ax2.grid(True, axis="y", alpha=0.25)
plt.tight_layout()
plt.savefig("figures/fig3_sharpness_and_classes.pdf", bbox_inches="tight")
plt.close()

# ---------------------------------------------------------------------------
# Figure 4: Historical Progression of Komlos Constant C_24 (2026) & Margin Profile
# ---------------------------------------------------------------------------
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.0))
labels_h = ["Kunisky (2023)\nlower bound", "This work\n(all-$d$, cert.)", "Akbas--Sra\n(Sep 2026)*", "Guo--Fang--Lu\n(Sep 2026)*", "Akbas--Sra\n(energy)", "Karingula--Lovett\n(Lean 4)"]
vals_h = [1.0 + math.sqrt(2.0), 6.83885, 6.90126, 3.0 * math.sqrt(2.0 * math.pi), 3.0 * math.pi, 36.0]
cols_h = ["#2ca02c", "#d62728", "#ff7f0e", "#9467bd", "#8c564b", "#7f7f7f"]
y_pos = np.arange(len(labels_h))
ax1.barh(y_pos, vals_h, color=cols_h, edgecolor="black", lw=0.7, height=0.6)
for y, v in zip(y_pos, vals_h):
    ax1.text(v + 0.4, y, f"{v:.4f}" if v < 10 else f"{v:.1f}", va="center", fontsize=8.5)
ax1.set_yticks(y_pos)
ax1.set_yticklabels(labels_h, fontsize=8.5)
ax1.set_xlabel(r"Constant value")
ax1.set_title(r"(a) Landscape of Komlós constant $C_{24}$ bounds")
ax1.set_xlim(0, 41.5)
ax1.grid(True, axis="x", alpha=0.25)

# Right panel: Certified exact-Z margin vs C in [6.8380, 6.8396]
Cs = np.linspace(6.8380, 6.8396, 40)
h_net_vals = []
for cv in Cs:
    h1, e1, _ = eval_h_and_defect(0.03, float(cv))
    h_net_vals.append((h1 - e1 - 2.0) * 1e5)
ax2.plot(Cs, h_net_vals, "-", lw=2.2, color="#d62728", label=r"Net margin $(h^*_{\mathrm{Gauss}} - E_{1\mathrm{D}} - 2)\times 10^5$")
ax2.axhline(0.0, color="black", ls="--", lw=1.1)
ax2.axvline(6.83885, color="#2ca02c", ls=":", lw=1.4, label=r"Tight cert. $C = 6.83885$")
ax2.axvline(6.83890, color="#1f77b4", ls=":", lw=1.4, label=r"Primary cert. $C = 6.83890$")
ax2.fill_between(Cs, 0, h_net_vals, where=np.array(h_net_vals) >= 0, color="#2ca02c", alpha=0.12)
ax2.set_xlabel(r"Candidate Komlós bound $C$ (at $a = 3/100$)")
ax2.set_ylabel(r"Certified margin ($\times 10^{-5}$)")
ax2.set_title(r"(b) Certified threshold crossing at $C \approx 6.83881$")
ax2.grid(True, alpha=0.25)
ax2.legend(loc="upper left", frameon=True)
plt.tight_layout()
plt.savefig("figures/fig4_history_and_margin.pdf", bbox_inches="tight")
plt.close()

print("ALL 4 VECTOR PDF FIGURES GENERATED SUCCESSFULLY.")
