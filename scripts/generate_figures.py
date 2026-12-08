#!/usr/bin/env python3
"""
Generate 3 publication-grade 300-DPI STIX figures for:
  "The Universal Orthogonal-Unitary Euler-Derivative Law, S_d-Bi-Invariant Rank-1 Factorization,
   Sharp Degree-4/5 Discriminant Floors, and the Dyson Beta-Trichotomy for Finite Free Commutators"
Author: Lluis Eriksson (editor@airr.science)
License: MIT
"""
from __future__ import annotations

import math
from fractions import Fraction
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

plt.rcParams.update({
    "font.family": "serif",
    "mathtext.fontset": "stix",
    "font.size": 10.2,
    "axes.titlesize": 10.8,
    "axes.labelsize": 10.0,
    "legend.fontsize": 8.4,
    "xtick.labelsize": 9.2,
    "ytick.labelsize": 9.2,
    "axes.linewidth": 0.9,
    "savefig.dpi": 300,
})

BASE = Path(__file__).resolve().parent.parent
OUT_DIR = BASE / "paper" / "figures"
OUT_DIR.mkdir(parents=True, exist_ok=True)


def a_U(d: int, j: int) -> float:
    val = Fraction(
        (math.factorial(d) ** 2) * math.factorial(j) * (d - j + 1),
        (math.factorial(2 * j) ** 2) * math.factorial(d - 2 * j) * math.factorial(d - j) * (d + 1),
    )
    return float(val)


def kernel_roots_y(d: int, orthogonal: bool = False) -> np.ndarray:
    m = d // 2
    coeffs = []
    for j in range(m + 1):
        c = a_U(d, j)
        if orthogonal:
            c *= (d + 2 - j) / (d + 2)
        coeffs.append(((-1) ** j) * c)
    # coeffs is for y^m, y^{m-1}, ..., y^0
    roots = np.roots(coeffs)
    roots = np.sort(np.real(roots))
    return roots


def fig1_euler_law_and_interlacing() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.8, 4.6), constrained_layout=True)

    # Panel (a): Dyson beta-multiplier law across j = 1..6 for d=m=12
    d = 12
    js = np.arange(1, d // 2 + 1)
    mult_O = [(d + 2 - j) / (d + 2) for j in js]
    mult_U = [1.0 for _ in js]
    mult_Sp = []
    prod = 1.0
    for j in js:
        k = j - 1
        prod *= (2 * (d + 1 - k)) / (2 * (d - k) + 1)
        mult_Sp.append(prod)

    ax1.axhline(1.0, color="#0d4f8b", lw=2.0, ls="--", label=r"Unitary $U(d)$ ($\beta=2$): baseline $= 1$")
    ax1.plot(js, mult_O, "o-", color="#1b9e77", lw=2.3, ms=7.2, markeredgecolor="black",
             label=r"Orthogonal $O(d)$ ($\beta=1$): $\frac{d+2-j}{d+2}$ (contraction)")
    ax1.plot(js, mult_Sp, "s-", color="#8b1e3f", lw=2.3, ms=6.8, markeredgecolor="black",
             label=r"Reduced $\mathrm{Sp}(m)$ ($\beta=4$): $\prod_{k<j}\frac{2(m+1-k)}{2(m-k)+1}$ (expansion)")

    ax1.fill_between(js, mult_O, 1.0, color="#1b9e77", alpha=0.11)
    ax1.fill_between(js, 1.0, mult_Sp, color="#8b1e3f", alpha=0.11)

    ax1.annotate(
        r"$j=6$: $\frac{8}{14}=\frac{4}{7}\approx 0.571$",
        xy=(6, mult_O[-1]), xytext=(3.15, 0.51),
        arrowprops=dict(arrowstyle="->", color="#126e52", lw=1.1),
        fontsize=8.5, color="#126e52", weight="bold",
        bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="#1b9e77", alpha=0.94),
    )
    ax1.annotate(
        rf"$j=6$: $\approx {mult_Sp[-1]:.3f} > 1$",
        xy=(6, mult_Sp[-1]), xytext=(4.15, 1.07),
        arrowprops=dict(arrowstyle="->", color="#8b1e3f", lw=1.1),
        fontsize=8.5, color="#8b1e3f", weight="bold",
        bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="#8b1e3f", alpha=0.94),
    )

    ax1.set_xticks(js)
    ax1.set_xlim(0.7, 6.35)
    ax1.set_ylim(0.44, 1.56)
    ax1.set_xlabel(r"Coefficient index $j$ (degree $2j$, $d = m = 12$)")
    ax1.set_ylabel(r"Multiplier ratio $c_{2j}^{(\beta)} / c_{2j}^{U}$")
    ax1.set_title(r"(a) Universal Dyson $\beta$-Multiplier Spectrum ($d=m=12$)")
    ax1.grid(True, ls=":", alpha=0.45)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.95)

    # Panel (b): Exact Rolle interlacing of kernel squared-roots y_k^O < y_k^U for d=4,6,8,10,12
    dims = [4, 6, 8, 10, 12]
    y_pos = np.arange(len(dims))
    for idx, dv in enumerate(dims):
        rU = kernel_roots_y(dv, orthogonal=False)
        rO = kernel_roots_y(dv, orthogonal=True)
        # Draw horizontal guide line
        ax2.plot([rO[0] * 0.65, rU[-1] * 1.4], [idx, idx], color="#cccccc", lw=1.0, zorder=1)
        # Draw arrows from each U root down to its strictly interlaced O root
        for u_val, o_val in zip(rU, rO):
            ax2.plot([o_val, u_val], [idx, idx], color="#555555", lw=1.7, zorder=2)
        ax2.scatter(rU, np.full_like(rU, idx + 0.08), marker="^", s=54, color="#0d4f8b",
                    edgecolor="black", linewidth=0.6, zorder=4,
                    label=r"$z_d^U$ squared roots $y_k^U$" if idx == 0 else None)
        ax2.scatter(rO, np.full_like(rO, idx - 0.08), marker="v", s=54, color="#1b9e77",
                    edgecolor="black", linewidth=0.6, zorder=4,
                    label=r"$z_d^O$ squared roots $y_k^O$" if idx == 0 else None)

    ax2.set_xscale("log")
    ax2.set_yticks(y_pos)
    ax2.set_yticklabels([f"$d={dv}$\n($m={dv//2}$)" for dv in dims])
    ax2.set_ylim(-0.6, len(dims) - 0.35)
    ax2.set_xlabel(r"Squared kernel root $y = x^2$ (log scale)")
    ax2.set_title(r"(b) Strict Rolle Interlacing $0 < y_1^O < y_1^U < \cdots < y_m^O < y_m^U$")
    ax2.grid(True, which="major", axis="x", ls=":", alpha=0.45)
    ax2.legend(loc="lower right", frameon=True, framealpha=0.95)

    fig.savefig(OUT_DIR / "fig1_euler_law_and_interlacing.pdf")
    fig.savefig(OUT_DIR / "fig1_euler_law_and_interlacing.png")
    plt.close(fig)


def fig2_s4_threshold_and_discriminant_landscape() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.8, 4.6), constrained_layout=True)

    # Panel (a): S_4-Bi-Invariant Ratio gamma_{4,2}/gamma_{4,1}^2 vs Sharp Threshold 9
    labels = [r"$O(4)$" + "\n(Haar)", r"$U(4)$" + "\n(Haar)", "Walsh\u2013Hadamard\n" + r"$H_4$ (576 elems)"]
    vals = [81.0 / 10.0, 135.0 / 16.0, 27.0 / 2.0]
    colors = ["#1b9e77", "#0d4f8b", "#b2182b"]
    bars = ax1.bar(labels, vals, width=0.52, color=colors, edgecolor="black", linewidth=0.9, zorder=3)
    ax1.axhline(9.0, color="#111111", lw=2.0, ls="--", zorder=4,
                label=r"Sharp universal $S_4$ wall $\gamma_{4,2}/\gamma_{4,1}^2 = 9$")
    ax1.axhspan(0, 9.0, color="#1b9e77", alpha=0.07, zorder=1)
    ax1.axhspan(9.0, 15.8, color="#b2182b", alpha=0.07, zorder=1)

    ann = [
        (r"$\frac{81}{10} = 8.10$" + "\n(Real-rooted)", True),
        (r"$\frac{135}{16} = 8.4375$" + "\n(Real-rooted)", True),
        (r"$\frac{27}{2} = 13.50$" + "\n" + r"(Shattered: $\Delta=-\frac{128}{9}$)", False),
    ]
    for bar, v, (txt, inside) in zip(bars, vals, ann):
        if inside:
            ax1.text(bar.get_x() + bar.get_width() / 2.0, v * 0.55, txt,
                     ha="center", va="center", fontsize=8.6, weight="bold", color="white", zorder=5)
        else:
            ax1.text(bar.get_x() + bar.get_width() / 2.0, v + 0.32, txt,
                     ha="center", va="bottom", fontsize=8.4, weight="bold", color="#7a0e1b", zorder=5)

    ax1.set_ylim(0, 15.8)
    ax1.set_ylabel(r"Bi-invariant curvature ratio $\gamma_{4,2}^\mu / (\gamma_{4,1}^\mu)^2$")
    ax1.set_title(r"(a) Sharp $S_4$-Bi-Invariant Real-Rootedness Wall ($= 9$)")
    ax1.grid(True, axis="y", ls=":", alpha=0.45, zorder=0)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.95)

    # Panel (b): Normalized discriminant Delta / (p_2(A)^2 p_2(B)^2) along diagonal u_A = u_B = u in [0, 1/6]
    u = np.linspace(0.0, 1.0 / 6.0, 300)
    disc_O4 = (2.0 / 9.0) ** 2 - 4.0 * (2.0 / 5.0) * (u ** 2)
    disc_U4 = (4.0 / 15.0) ** 2 - 4.0 * (3.0 / 5.0) * (u ** 2)
    disc_H4 = (1.0 / 3.0) ** 2 - 4.0 * (3.0 / 2.0) * (u ** 2)

    ax2.axhline(0.0, color="#111111", lw=1.4, ls="-", zorder=2)
    ax2.plot(u, disc_O4, color="#1b9e77", lw=2.3, label=r"$O(4)$: floor $+\frac{2}{405}\approx +0.00494$")
    ax2.plot(u, disc_U4, color="#0d4f8b", lw=2.3, label=r"$U(4)$: floor $+\frac{1}{225}\approx +0.00444$")
    ax2.plot(u, disc_H4, color="#b2182b", lw=2.3, ls="-.", label=r"$H_4$: crosses $0$ at $u=\frac{1}{3\sqrt{6}}$, min $-\frac{1}{18}$")

    # Fill negative region for H4
    u_crit = 1.0 / (3.0 * math.sqrt(6.0))
    mask = u >= u_crit
    ax2.fill_between(u[mask], disc_H4[mask], 0.0, color="#b2182b", alpha=0.16)

    ax2.scatter([1.0 / 6.0, 1.0 / 6.0, 1.0 / 6.0],
                [2.0 / 405.0, 1.0 / 225.0, -1.0 / 18.0],
                color=["#1b9e77", "#0d4f8b", "#b2182b"], s=52, edgecolor="black", zorder=5)

    ax2.annotate(
        r"Balanced corner $\tau=\frac{1}{6}$:" + "\n" + r"$O(4), U(4) > 0$; $H_4 = -\frac{1}{18} < 0$",
        xy=(1.0 / 6.0, -1.0 / 18.0), xytext=(0.055, -0.052),
        arrowprops=dict(arrowstyle="->", color="#b2182b", lw=1.1),
        fontsize=8.3, color="#7a0e1b", weight="bold",
        bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="#b2182b", alpha=0.93),
    )

    ax2.set_xlim(0.0, 0.175)
    ax2.set_ylim(-0.070, 0.125)
    ax2.set_xlabel(r"Spectral invariant $\tau = e_4(\mathrm{Sym}(p_A))/e_2(\mathrm{Sym}(p_A))^2 \in [0, 1/6]$")
    ax2.set_ylabel(r"Normalized discriminant $\Delta / (p_2(u_A)^2 p_2(u_B)^2)$")
    ax2.set_title(r"(b) Degree-4 Discriminant Floors vs $H_4$ Shattering ($\tau_A = \tau_B$)")
    ax2.grid(True, ls=":", alpha=0.45)
    ax2.legend(loc="upper right", frameon=True, framealpha=0.95)

    fig.savefig(OUT_DIR / "fig2_s4_threshold_and_discriminant_landscape.pdf")
    fig.savefig(OUT_DIR / "fig2_s4_threshold_and_discriminant_landscape.png")
    plt.close(fig)


def fig3_dyson_trichotomy_and_kramers_shattering() -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.8, 4.6), constrained_layout=True)

    # Panel (a): Complex-plane root portrait for balanced A = B = diag(1,1,-1,-1) (p2 = 4)
    # O(4): c2 = (2/9)*16 = 32/9, c4 = (2/5)*(4/9)*16? Wait: e4 = (7*16-12*4)/24 = 64/24 = 8/3, e4^2 = 64/9
    # c4_O4 = (2/5)*(64/9) = 128/45; c2_U4 = (4/15)*16 = 64/15, c4_U4 = (3/5)*(64/9) = 64/15
    # c2_H4 = (1/3)*16 = 16/3, c4_H4 = (3/2)*(64/9) = 32/3
    # c2_Sp2 = 32/5, c4_Sp2 = 384/35
    polys = [
        (r"$O(4)$ (4 real roots)", [1.0, 0.0, -32.0 / 9.0, 0.0, 128.0 / 45.0], "#1b9e77", "o", 72),
        (r"$U(4)$ (4 real roots)", [1.0, 0.0, -64.0 / 15.0, 0.0, 64.0 / 15.0], "#0d4f8b", "^", 76),
        (r"$H_4$ (complex, $\Delta=-\frac{128}{9}$)", [1.0, 0.0, -16.0 / 3.0, 0.0, 32.0 / 3.0], "#d95f02", "D", 66),
        (r"$\mathrm{Sp}(2)$ (complex, $\Delta=-\frac{512}{175}$)", [1.0, 0.0, -32.0 / 5.0, 0.0, 384.0 / 35.0], "#8b1e3f", "X", 84),
    ]

    ax1.axhline(0.0, color="#222222", lw=1.1, ls="-", zorder=1)
    ax1.axvline(0.0, color="#888888", lw=0.9, ls=":", zorder=1)

    for lbl, coeffs, col, mk, sz in polys:
        rts = np.roots(coeffs)
        ax1.scatter(np.real(rts), np.imag(rts), s=sz, color=col, marker=mk,
                    edgecolor="black", linewidth=0.7, zorder=4, label=lbl)

    ax1.annotate(
        r"Kramers shattering" + "\n" + r"$\mathrm{Im}(x) \neq 0$",
        xy=(1.805, 0.258), xytext=(0.45, 0.62),
        arrowprops=dict(arrowstyle="->", color="#8b1e3f", lw=1.1),
        fontsize=8.4, color="#8b1e3f", weight="bold",
        bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="#8b1e3f", alpha=0.93),
    )
    ax1.annotate(
        r"$O(4)$ roots contract" + "\n" + r"inside $U(4)$ roots",
        xy=(1.55, 0.0), xytext=(0.55, -0.78),
        arrowprops=dict(arrowstyle="->", color="#126e52", lw=1.1),
        fontsize=8.3, color="#126e52", weight="bold",
        bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="#1b9e77", alpha=0.93),
    )

    ax1.set_xlim(-2.35, 2.35)
    ax1.set_ylim(-1.05, 1.05)
    ax1.set_xlabel(r"$\mathrm{Re}(x)$")
    ax1.set_ylabel(r"$\mathrm{Im}(x)$")
    ax1.set_title(r"(a) Complex Root Portrait for Balanced $A=B=\mathrm{diag}(1,1,-1,-1)$")
    ax1.grid(True, ls=":", alpha=0.45)
    ax1.legend(loc="upper left", fontsize=7.9, frameon=True, framealpha=0.95)

    # Panel (b): All-beta reduced discriminant ratio (6b+4)/(6b+3) > 1 vs Complexified Sp(m) negative ratio
    betas = np.linspace(0.5, 10.0, 250)
    red_ratio = (6.0 * betas + 4.0) / (6.0 * betas + 3.0)
    ax2.plot(betas, red_ratio, color="#0d4f8b", lw=2.4,
             label=r"Kramers-reduced $r=2, m=4$: $\frac{c_2^2}{4 c_4} = \frac{6\beta+4}{6\beta+3} > 1$")
    for bv, tag, dx, dy in [(1, r"$\beta=1$ ($\frac{10}{9}$)", 0.32, 0.025),
                            (2, r"$\beta=2$ ($\frac{16}{15}$)", 0.12, 0.028),
                            (4, r"$\beta=4$ ($\frac{28}{27}$)", 0.0, 0.032)]:
        rv = (6.0 * bv + 4.0) / (6.0 * bv + 3.0)
        ax2.scatter([bv], [rv], s=60, color="#1b9e77" if bv == 1 else ("#0d4f8b" if bv == 2 else "#8b1e3f"),
                    edgecolor="black", zorder=5)
        ax2.text(bv + dx, rv + dy, tag, ha="center", va="bottom", fontsize=8.2, weight="bold")

    # Also plot complexified Sp(m) ratio c_2^2 / (4 c_4) = (E[Y])^2 / E[Y^2] < 1 for m = 2..10
    ms = np.arange(2, 11)
    sp_complex_ratio = []
    for mv in ms:
        # t ~ Beta(2, 2m - 2), Y = t(1-t)
        # E[Y] = B(3, 2m-1)/B(2, 2m-2) = 2*(2m-2) / ((2m)*(2m+1)) = (2m-2) / (m*(2m+1))
        # E[Y^2] = B(4, 2m)/B(2, 2m-2) = (3*2)*(2m-1)*(2m-2) / ((2m)*(2m+1)*(2m+2)*(2m+3))
        ey = (2.0 * (2 * mv - 2)) / (2 * mv * (2 * mv + 1))
        ey2 = (6.0 * (2 * mv - 1) * (2 * mv - 2)) / (2 * mv * (2 * mv + 1) * (2 * mv + 2) * (2 * mv + 3))
        sp_complex_ratio.append((ey ** 2) / ey2)

    ax2.plot(ms, sp_complex_ratio, "X--", color="#8b1e3f", lw=2.0, ms=6.8, markeredgecolor="black",
             label=r"Complexified $\mathrm{Sp}(m)$ ($r=1$, $m=\beta$ axis): $\frac{(\mathbb{E}[Y])^2}{\mathbb{E}[Y^2]} < 1$")

    ax2.axhline(1.0, color="#111111", lw=1.6, ls=":", label=r"Real-rootedness threshold $c_2^2 / (4 c_4) = 1$")
    ax2.axhspan(1.0, 1.24, color="#1b9e77", alpha=0.07)
    ax2.axhspan(0.60, 1.0, color="#8b1e3f", alpha=0.07)

    sp2_frac = Fraction(14, 15)
    ax2.annotate(
        rf"$\mathrm{{Sp}}(2)$: $\frac{{14}}{{15}} \approx {float(sp2_frac):.3f} < 1$" + "\n" + r"($\Delta = -\frac{512}{175} < 0$)",
        xy=(2.0, sp_complex_ratio[0]), xytext=(2.8, 0.70),
        arrowprops=dict(arrowstyle="->", color="#8b1e3f", lw=1.1),
        fontsize=8.3, color="#8b1e3f", weight="bold",
        bbox=dict(boxstyle="round,pad=0.22", fc="white", ec="#8b1e3f", alpha=0.93),
    )

    ax2.set_xlim(0.4, 10.3)
    ax2.set_ylim(0.62, 1.22)
    ax2.set_xlabel(r"Dyson index $\beta$ (top curve) / quaternionic dimension $m$ (bottom curve)")
    ax2.set_ylabel(r"Quadratic discriminant ratio $c_2^2 / (4 c_4)$")
    ax2.set_title(r"(b) Reduced All-$\beta$ Positivity vs Complexified $\mathrm{Sp}(m)$ Shattering")
    ax2.grid(True, ls=":", alpha=0.45)
    ax2.legend(loc="center right", fontsize=7.8, frameon=True, framealpha=0.95)

    fig.savefig(OUT_DIR / "fig3_dyson_trichotomy_and_kramers_shattering.pdf")
    fig.savefig(OUT_DIR / "fig3_dyson_trichotomy_and_kramers_shattering.png")
    plt.close(fig)


if __name__ == "__main__":
    fig1_euler_law_and_interlacing()
    fig2_s4_threshold_and_discriminant_landscape()
    fig3_dyson_trichotomy_and_kramers_shattering()
    print("ALL 3 PUBLICATION-GRADE STIX 300-DPI FIGURES GENERATED:", sorted(p.name for p in OUT_DIR.iterdir()))
