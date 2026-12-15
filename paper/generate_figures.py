#!/usr/bin/env python3
"""
Generate 4 publication-grade vector PDF figures for SSR_K3_Lower_Bounds_V5.tex.
Reads exact rational Bernstein subinterval certificates from ../ssr-v5-lab/certs/.
"""

import math
import os
import re
from fractions import Fraction
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, FancyArrowPatch
from mpl_toolkits.axes_grid1.inset_locator import inset_axes

OUT_DIR = "/Users/ivanbesevic/Documents/work/ssr-v5-paper-staging/figures"
CERT_DIR = "/Users/ivanbesevic/Documents/work/ssr-v5-lab/certs"
os.makedirs(OUT_DIR, exist_ok=True)

# Clean AMS-compatible typography
plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["DejaVu Serif", "Computer Modern Roman", "Times New Roman"],
    "mathtext.fontset": "cm",
    "font.size": 9.5,
    "axes.titlesize": 10.4,
    "axes.labelsize": 9.4,
    "xtick.labelsize": 8.4,
    "ytick.labelsize": 8.4,
    "legend.fontsize": 8.0,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
    "axes.linewidth": 0.8,
    "axes.edgecolor": "#333333",
    "grid.color": "#D8DEE9",
    "grid.linewidth": 0.6,
})

NAVY = "#1B365D"
CRIMSON = "#B22222"
TEAL = "#00798C"
AMBER = "#C86D14"
PURPLE = "#5B3E96"
SLATE = "#4A5568"
LIGHT_BG = "#F7F9FC"


def parse_bernstein_summary(path):
    """Parse sub[i] = [lo, hi], min = val lines from Bernstein certificate."""
    subs = []
    pat = re.compile(r"^sub\[(\d+)\]\s*=\s*\[([^,]+),\s*([^\]]+)\],\s*min\s*=\s*([0-9.eE+-]+)")
    with open(path, "r", encoding="utf-8") as f:
        for line in f:
            m = pat.match(line.strip())
            if m:
                idx = int(m.group(1))
                lo = float(Fraction(m.group(2).strip()))
                hi = float(Fraction(m.group(3).strip()))
                bmin = float(m.group(4))
                subs.append((idx, lo, hi, bmin))
    return subs


def phi_shared(a):
    """Exact shared degree-28 polynomial Phi_3_1D(a) = -Phi_42_1D(a)."""
    return (
        3.0 * (2.0 ** 38)
        * (a ** 7)
        * ((2.0 - a) ** 3)
        * ((1.0 - a) ** 9)
        * (3.0 * a - 2.0)
        * ((3.0 * a - 1.0) ** 2)
        * ((2.0 * a - 1.0) ** 6)
    )


def make_fig1():
    """Fig 1: Exact shared degree-28 polynomial profile Phi_3 and Phi_42 + Bernstein caps."""
    subs3 = parse_bernstein_summary(os.path.join(CERT_DIR, "phi3_5980_bernstein_1d.txt"))
    subs42 = parse_bernstein_summary(os.path.join(CERT_DIR, "phi42_305_bernstein_1d.txt"))

    fig = plt.figure(figsize=(10.6, 7.1))
    gs = fig.add_gridspec(2, 2, height_ratios=[1.05, 1.18], hspace=0.40, wspace=0.25)

    # --- Top wide panel: Signed duality profile P(a) ---
    ax_top = fig.add_subplot(gs[0, :])
    a_left = np.linspace(0.5, 2.0 / 3.0, 500)
    a_right = np.linspace(2.0 / 3.0, 1.0, 700)
    y_left = phi_shared(a_left)      # negative on (1/2, 2/3)
    y_right = phi_shared(a_right)    # positive on (2/3, 1)

    ax_top.axhline(0, color="#222222", lw=0.9)
    ax_top.axvline(2.0 / 3.0, color=SLATE, ls=":", lw=1.0)

    ax_top.axvspan(151 / 256, 2 / 3, color=TEAL, alpha=0.14, label=r"Face A cap $a \in [\frac{151}{256}, \frac{2}{3}]$")
    ax_top.axvspan(45 / 64, 55 / 64, color=AMBER, alpha=0.14, label=r"$\Sigma_{3,3}$ cap $a \in [\frac{45}{64}, \frac{55}{64}]$")

    ax_top.plot(a_left, y_left, color=TEAL, lw=2.0, label=r"$P(a) = -\Phi_{4,2,\mathrm{1D}}(a)$ on $[\frac{1}{2}, \frac{2}{3}]$")
    ax_top.plot(a_right, y_right, color=NAVY, lw=2.0, label=r"$P(a) = +\Phi_{3,\mathrm{1D}}(a)$ on $[\frac{2}{3}, 1]$")

    a42_star = 0.6374230484586988
    a3_star = 0.7809236095488806
    p42_star = -phi_shared(a42_star)
    p3_star = phi_shared(a3_star)

    ax_top.scatter([a42_star], [-p42_star], color=TEAL, edgecolor="white", s=46, zorder=6)
    ax_top.scatter([a3_star], [p3_star], color=CRIMSON, edgecolor="white", s=50, zorder=6)
    ax_top.scatter([2.0 / 3.0], [0.0], color="#222222", s=28, zorder=6)

    ax_top.annotate(
        r"$(3,3)$ peak: $a_3^* \approx 0.780924$" + "\n" + r"$\Phi_3^* = 5979.8595 < 5980$",
        xy=(a3_star, p3_star), xytext=(0.865, 4450),
        fontsize=8.3, color=NAVY,
        bbox=dict(boxstyle="round,pad=0.30", fc="white", ec=NAVY, lw=0.75, alpha=0.96),
        arrowprops=dict(arrowstyle="->", color=NAVY, lw=0.95, connectionstyle="arc3,rad=-0.12")
    )
    ax_top.annotate(
        r"$(4,2)$ lobe: $a_{4,2}^* \approx 0.637423$" + "\n" + r"$-\Phi_{4,2}^* = -304.0017 > -305$",
        xy=(a42_star, -p42_star), xytext=(0.506, 1300),
        fontsize=8.3, color=TEAL,
        bbox=dict(boxstyle="round,pad=0.30", fc="white", ec=TEAL, lw=0.75, alpha=0.96),
        arrowprops=dict(arrowstyle="->", color=TEAL, lw=0.95, connectionstyle="arc3,rad=0.16")
    )
    ax_top.annotate(
        r"Shared zero $a = \frac{2}{3}$",
        xy=(2.0 / 3.0, 0), xytext=(0.678, -680),
        fontsize=8.1, color=SLATE,
        arrowprops=dict(arrowstyle="->", color=SLATE, lw=0.85)
    )

    ax_top.set_xlim(0.495, 1.005)
    ax_top.set_ylim(-1000, 6850)
    ax_top.set_xlabel(r"Parameter $a$")
    ax_top.set_ylabel(r"Shared degree-28 profile $P(a)$")
    ax_top.set_title(
        r"(a) Exact $(4,2)\leftrightarrow(3,3)$ Duality: $P(a) = 3\cdot 2^{38} a^7(2-a)^3(1-a)^9(3a-2)(3a-1)^2(2a-1)^6$ (shared $Q_{\mathrm{crit}}(a)=0$)",
        pad=7
    )
    ax_top.grid(True, alpha=0.55)
    ax_top.legend(loc="upper left", frameon=True, framealpha=0.96, ncol=2, fontsize=7.6)

    # --- Bottom-Left panel: (4,2) 4-subinterval Bernstein cap ---
    ax_bl = fig.add_subplot(gs[1, 0])
    a42_grid = np.linspace(151 / 256, 2 / 3, 600)
    y42_grid = -phi_shared(a42_grid)

    ax_bl.axhline(305.0, color=CRIMSON, ls="--", lw=1.3, label=r"Exact ceiling $305$", zorder=4)
    ax_bl.plot(a42_grid, y42_grid, color=TEAL, lw=2.0, label=r"$\Phi_{4,2,\mathrm{1D}}(a)$", zorder=5)

    for idx, lo, hi, bmin in subs42:
        cap = 305.0 - bmin
        ax_bl.hlines(cap, lo, hi, colors=AMBER, lw=2.2, zorder=6,
                     label="4-subinterval Bernstein cap" if idx == 0 else None)
        ax_bl.fill_between([lo, hi], cap, 305.0, color=AMBER, alpha=0.16, zorder=2)
        ax_bl.axvline(lo, color="#999999", ls=":", lw=0.7)
    ax_bl.axvline(subs42[-1][2], color="#999999", ls=":", lw=0.7)

    ax_bl.scatter([a42_star], [p42_star], color=CRIMSON, edgecolor="white", s=38, zorder=7)
    ax_bl.set_xlim(151 / 256 - 0.003, 2 / 3 + 0.003)
    ax_bl.set_ylim(-5, 330)
    ax_bl.set_xlabel(r"$a \in [\frac{151}{256}, \frac{2}{3}]$")
    ax_bl.set_ylabel(r"$\Phi_{4,2,\mathrm{1D}}(a)$")
    ax_bl.set_title(r"(b) Pillar 2: 4-Subinterval Bernstein Cap ($\Phi_{4,2} \leq 305$)", pad=6)
    ax_bl.grid(True, alpha=0.55)
    leg_bl = ax_bl.legend(loc="lower left", frameon=True, framealpha=0.97, fontsize=7.3)
    leg_bl.set_zorder(20)

    # Zoomed inset positioned cleanly above the legend
    ins42 = inset_axes(ax_bl, width="45%", height="36%", loc="lower right",
                       bbox_to_anchor=(-0.05, 0.31, 1.0, 1.0), bbox_transform=ax_bl.transAxes)
    ins42.set_zorder(15)
    s2 = subs42[2]
    a_ins = np.linspace(s2[1], s2[2], 300)
    ins42.axhline(305.0, color=CRIMSON, ls="--", lw=1.0)
    ins42.hlines(305.0 - s2[3], s2[1], s2[2], colors=AMBER, lw=1.8)
    ins42.fill_between([s2[1], s2[2]], 305.0 - s2[3], 305.0, color=AMBER, alpha=0.22)
    ins42.plot(a_ins, -phi_shared(a_ins), color=TEAL, lw=1.5)
    ins42.scatter([a42_star], [p42_star], color=CRIMSON, s=22, zorder=6)
    ins42.set_xlim(s2[1] - 0.0005, s2[2] + 0.0005)
    ins42.set_ylim(302.6, 305.5)
    ins42.set_xticks([0.630, 0.637, 0.645])
    ins42.tick_params(labelsize=6.7)
    ins42.set_title(r"Subinterval 2: $\min b_r = +0.1992$", fontsize=7.1, pad=2.5,
                    bbox=dict(boxstyle="round,pad=0.14", fc="white", ec="none", alpha=0.88))
    ins42.grid(True, alpha=0.45)

    # --- Bottom-Right panel: (3,3) 16-subinterval Bernstein cap ---
    ax_br = fig.add_subplot(gs[1, 1])
    a3_grid = np.linspace(45 / 64, 55 / 64, 800)
    y3_grid = phi_shared(a3_grid)

    ax_br.axhline(5980.0, color=CRIMSON, ls="--", lw=1.3, label=r"Exact ceiling $5980$", zorder=4)
    ax_br.plot(a3_grid, y3_grid, color=NAVY, lw=2.0, label=r"$\Phi_{3,\mathrm{1D}}(a)$", zorder=5)

    for idx, lo, hi, bmin in subs3:
        cap = 5980.0 - bmin
        ax_br.hlines(cap, lo, hi, colors=AMBER, lw=2.0, zorder=6,
                     label="16-subinterval Bernstein cap" if idx == 0 else None)
        ax_br.fill_between([lo, hi], cap, 5980.0, color=AMBER, alpha=0.16, zorder=2)
        if idx % 2 == 0:
            ax_br.axvline(lo, color="#AAAAAA", ls=":", lw=0.6)
    ax_br.axvline(subs3[-1][2], color="#AAAAAA", ls=":", lw=0.6)

    ax_br.scatter([a3_star], [p3_star], color=CRIMSON, edgecolor="white", s=38, zorder=7)
    ax_br.set_xlim(45 / 64 - 0.004, 55 / 64 + 0.004)
    ax_br.set_ylim(1350, 6280)
    ax_br.set_xlabel(r"$a \in [\frac{45}{64}, \frac{55}{64}]$")
    ax_br.set_ylabel(r"$\Phi_{3,\mathrm{1D}}(a)$")
    ax_br.set_title(r"(c) Pillar 1: 16-Subinterval Bernstein Cap ($\Phi_3 \leq 5980$)", pad=6)
    ax_br.grid(True, alpha=0.55)
    leg_br = ax_br.legend(loc="lower left", frameon=True, framealpha=0.97, fontsize=7.3)
    leg_br.set_zorder(20)

    # Zoomed inset positioned cleanly above the legend
    ins3 = inset_axes(ax_br, width="45%", height="36%", loc="lower right",
                      bbox_to_anchor=(-0.05, 0.31, 1.0, 1.0), bbox_transform=ax_br.transAxes)
    ins3.set_zorder(15)
    s7, s8 = subs3[7], subs3[8]
    a_ins3 = np.linspace(s7[1], s8[2], 400)
    ins3.axhline(5980.0, color=CRIMSON, ls="--", lw=1.0)
    for s in (s7, s8):
        ins3.hlines(5980.0 - s[3], s[1], s[2], colors=AMBER, lw=1.8)
        ins3.fill_between([s[1], s[2]], 5980.0 - s[3], 5980.0, color=AMBER, alpha=0.22)
    ins3.axvline(s7[2], color="#888888", ls=":", lw=0.7)
    ins3.plot(a_ins3, phi_shared(a_ins3), color=NAVY, lw=1.5)
    ins3.scatter([a3_star], [p3_star], color=CRIMSON, s=22, zorder=6)
    ins3.set_xlim(0.774, 0.786)
    ins3.set_ylim(5976.8, 5980.55)
    ins3.set_xticks([0.775, 0.780, 0.785])
    ins3.tick_params(labelsize=6.7)
    ins3.set_title("Subintervals 7\u20138: " + r"$\min b_r = +0.0089$", fontsize=7.1, pad=2.5,
                   bbox=dict(boxstyle="round,pad=0.14", fc="white", ec="none", alpha=0.88))
    ins3.grid(True, alpha=0.45)

    out = os.path.join(OUT_DIR, "fig1_phi3_phi42_duality.pdf")
    fig.savefig(out, bbox_inches="tight")
    plt.close(fig)
    print("Saved", out)


def make_fig2():
    """Fig 2: Minimal PTE-6 sextic witness interlacing + narrow-window constant growth C_k."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.6, 4.55), gridspec_kw={"width_ratios": [1.22, 1.0], "wspace": 0.27})

    # --- Left panel: Sextic interlacing for u={0,3,5,11,13,16} vs v={1,1,8,8,15,15} ---
    u = [0, 3, 5, 11, 13, 16]
    v = [1, 1, 8, 8, 15, 15]
    x = np.linspace(-0.24, 16.24, 1200)
    Pu = np.ones_like(x)
    Pv = np.ones_like(x)
    for ui in u:
        Pu *= (x - ui)
    for vj in v:
        Pv *= (x - vj)
    scale = 1e4
    ax1.axhline(0, color="#222222", lw=0.85)
    ax1.axhline(-1.44, color=SLATE, ls=":", lw=0.8)
    ax1.plot(x, Pu / scale, color=NAVY, lw=1.9, label=r"$P_u(x) = \prod_{i=1}^6 (x - u_i)$")
    ax1.plot(x, Pv / scale, color=CRIMSON, lw=1.8, ls="--",
             label=r"$P_v(x) = P_u(x) + 14\,400 = (x-1)^2(x-8)^2(x-15)^2$")

    ax1.scatter(u, np.zeros(len(u)), color=NAVY, s=38, zorder=6, label=r"$u = \{0,3,5,11,13,16\}$")
    ax1.scatter([1, 8, 15], [0, 0, 0], color=CRIMSON, marker="D", s=40, zorder=7,
                label=r"$v = \{1,1,8,8,15,15\}$ (double roots)")

    ax1.annotate(
        "", xy=(8, 0.0), xytext=(8, -1.44),
        arrowprops=dict(arrowstyle="<->", color=TEAL, lw=1.6)
    )
    ax1.text(8.38, -0.82, r"$\Delta e_6 = 14\,400 = 2D_6$" + "\n" + r"(sharp min gap, $L=16$)",
             fontsize=8.0, color=TEAL, va="center",
             bbox=dict(boxstyle="round,pad=0.26", fc="white", ec=TEAL, lw=0.75, alpha=0.96))

    for ui in u:
        ax1.text(ui, -0.22 if ui not in (0, 16) else 0.22, f"{ui}",
                 ha="center", va="top" if ui not in (0, 16) else "bottom",
                 fontsize=7.6, color=NAVY, fontweight="bold")
    for vj in [1, 8, 15]:
        ax1.text(vj, 0.18, f"{vj}" + r"$^2$", ha="center", va="bottom",
                 fontsize=7.6, color=CRIMSON, fontweight="bold")

    ax1.set_xlim(-0.55, 16.55)
    ax1.set_ylim(-1.90, 3.25)
    ax1.set_xlabel(r"$x$")
    ax1.set_ylabel(r"Polynomial value ($\times 10^4$)")
    ax1.set_title(r"(a) Unique Minimal PTE-6 Witness & Sextic Interlacing", pad=7)
    ax1.grid(True, alpha=0.55)
    ax1.legend(loc="upper center", frameon=True, framealpha=0.97, fontsize=7.25, ncol=1)

    # --- Right panel: Narrow-window leading constants C_k(1/2), C_k(1/3), C_k(1/4) ---
    ks = np.array([2, 3, 4, 5, 6])
    mult = {2: 1, 3: 2, 4: 6, 5: 210, 6: 120}
    c_half, c_third, c_fourth = [], [], []
    for k in ks:
        for r, lst in [(2, c_half), (3, c_third), (4, c_fourth)]:
            prod = Fraction(1)
            for j in range(k):
                prod *= abs(Fraction(1, r) - j)
            lst.append(float(mult[k] * prod))

    ax2.semilogy(ks, c_half, "-o", color=NAVY, lw=2.0, ms=6.0, label=r"$C_k(\frac{1}{2})$ (square roots)")
    ax2.semilogy(ks, c_third, "-s", color=CRIMSON, lw=2.0, ms=5.8, label=r"$C_k(\frac{1}{3})$ (cube roots)")
    ax2.semilogy(ks, c_fourth, "--^", color=TEAL, lw=1.4, ms=5.0, alpha=0.85, label=r"$C_k(\frac{1}{4})$ (fourth roots)")

    labels_half = [r"$\frac{1}{4}$", r"$\frac{3}{4}$", r"$\frac{45}{8}$", r"$\frac{11025}{16}$", r"$\frac{14175}{8}$"]
    offsets_half = [(0, -15), (0, -15), (0, -15), (8, -15), (-14, -17)]
    for k, val, lab, (dx, dy) in zip(ks, c_half, labels_half, offsets_half):
        ax2.annotate(lab, xy=(k, val), xytext=(dx, dy), textcoords="offset points",
                     ha="center", va="top", fontsize=7.8, color=NAVY)

    labels_third = [r"$\frac{2}{9}$", r"$\frac{20}{27}$", r"$\frac{160}{27}$", r"$\frac{61600}{81}$", r"$\frac{492800}{243}$"]
    offsets_third = [(0, 9), (0, 9), (0, 9), (-11, 9), (-15, 9)]
    for k, val, lab, (dx, dy) in zip(ks, c_third, labels_third, offsets_third):
        ax2.annotate(lab, xy=(k, val), xytext=(dx, dy), textcoords="offset points",
                     ha="center", va="bottom", fontsize=7.8, color=CRIMSON)

    ax2.axvspan(5.68, 6.32, color=AMBER, alpha=0.14)
    ax2.text(6.0, 0.08, "New\n(Pillar 3)", ha="center", va="bottom", fontsize=7.6, color=AMBER, fontweight="bold")

    ax2.set_xticks(ks)
    ax2.set_xlim(1.65, 6.42)
    ax2.set_ylim(0.055, 16000)
    ax2.set_xlabel(r"Number of terms per side $k$")
    ax2.set_ylabel(r"Sharp narrow-window constant $C_k(1/r)$")
    ax2.set_title(r"(b) Exact Constant Growth $C_k(\alpha) = \frac{|\Delta e_k|_{\min}}{(k-1)!}\prod_{j=0}^{k-1}|\alpha-j|$", pad=7)
    ax2.grid(True, which="major", alpha=0.55)
    ax2.grid(True, which="minor", alpha=0.22)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.96, fontsize=7.7)

    out = os.path.join(OUT_DIR, "fig2_k6_pte_interlacing.pdf")
    fig.savefig(out, bbox_inches="tight")
    plt.close(fig)
    print("Saved", out)


def make_fig3():
    """Fig 3: Log-scale comparison of norm-product bounds log10(Phi_k) across k=3..7."""
    ks = np.array([3, 4, 5, 6, 7])

    v3_bipartite = [math.log10(2 * math.e) + (2**(2*k - 2) - 0.5) * math.log10(1.5 * k) for k in ks]
    parseval4 = [math.log10(4.2e9), 42.4818, 204.4465, 961.1678, 4286.7833]
    v5_hermite = [math.log10(5980.0), 38.9500, 202.0500, 941.1500, 4179.5500]
    lower_barriers = [math.log10(5979.859458), 22.939209, 119.198109, 567.641551, 2572.605411]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.6, 4.55), gridspec_kw={"width_ratios": [1.18, 1.0], "wspace": 0.27})

    # --- Left panel: log10(Phi_k) on log scale ---
    ax1.semilogy(ks, v3_bipartite, ":^", color=SLATE, lw=1.5, ms=5.5, label=r"v3 BipartiteSOS ($2e(\frac{3}{2}k)^{E_k}$)")
    ax1.semilogy(ks, parseval4, "--s", color=AMBER, lw=1.8, ms=5.5, label=r"Parseval-4 baseline (v4 for $k=4,5,6$)")
    ax1.semilogy(ks, v5_hermite, "-o", color=NAVY, lw=2.2, ms=6.2, label=r"v5 Certified Ceiling (Kernel $k=3$; Hermite $k=4\dots 7$)")
    ax1.semilogy(ks, lower_barriers, "-D", color=CRIMSON, lw=1.9, ms=5.8, label=r"Exact Collapse Lower Barriers ($\max \Phi_k$)")
    ax1.fill_between(ks, lower_barriers, v5_hermite, color=TEAL, alpha=0.12, label="Remaining upper/lower gap")

    ax1.annotate(
        r"$k=3$: gap closed!" + "\n" + r"$5979.86 < \max\Phi_3 \leq 5980$",
        xy=(3.0, math.log10(5980.0)), xytext=(2.88, 185.0),
        fontsize=7.5, color=NAVY,
        bbox=dict(boxstyle="round,pad=0.25", fc="white", ec=NAVY, lw=0.75, alpha=0.96),
        arrowprops=dict(arrowstyle="->", color=NAVY, lw=0.85, connectionstyle="arc3,rad=0.14")
    )
    ax1.annotate(r"$10^{941.15}$", xy=(6, 941.15), xytext=(5.12, 1750),
                 fontsize=7.8, color=NAVY, ha="center",
                 arrowprops=dict(arrowstyle="->", color=NAVY, lw=0.75))
    ax1.annotate(r"$10^{567.64}$", xy=(6, 567.64), xytext=(6.06, 210),
                 fontsize=7.8, color=CRIMSON, ha="center",
                 arrowprops=dict(arrowstyle="->", color=CRIMSON, lw=0.75))
    ax1.annotate(r"$10^{4179.55}$", xy=(7, 4179.55), xytext=(6.02, 6200),
                 fontsize=7.8, color=NAVY, ha="center",
                 arrowprops=dict(arrowstyle="->", color=NAVY, lw=0.75))
    ax1.annotate(r"$10^{2572.61}$", xy=(7, 2572.61), xytext=(6.78, 880),
                 fontsize=7.8, color=CRIMSON, ha="center",
                 arrowprops=dict(arrowstyle="->", color=CRIMSON, lw=0.75))

    ax1.set_xticks(ks)
    ax1.set_xlim(2.7, 7.3)
    ax1.set_ylim(2.2, 11500)
    ax1.set_xlabel(r"Number of square roots per side $k$")
    ax1.set_ylabel(r"$\log_{10}(\Phi_k)$  (log scale)")
    ax1.set_title(r"(a) Norm-Product Bounds vs. Collapse Barriers ($k=3,\dots,7$)", pad=7)
    ax1.grid(True, which="major", alpha=0.55)
    ax1.grid(True, which="minor", alpha=0.20)
    ax1.legend(loc="lower right", frameon=True, framealpha=0.97, fontsize=6.95)

    # --- Right panel: Orders of magnitude saved over Parseval-4 (k=4,5,6,7) ---
    k_p4 = np.array([4, 5, 6, 7])
    saved_hermite = [42.4818 - 38.9500, 204.4465 - 202.0500, 961.1678 - 941.1500, 4286.7833 - 4179.5500]
    saved_taylor = [42.4818 - 38.9600, 204.4465 - 202.3300, 961.1678 - 942.7900, 4286.7833 - 4186.7000]

    w = 0.34
    bars_h = ax2.bar(k_p4 - w / 2, saved_hermite, width=w, color=NAVY, edgecolor="white", lw=0.7,
                     label="Hermite cubic (sharpest)")
    bars_t = ax2.bar(k_p4 + w / 2, saved_taylor, width=w, color=TEAL, edgecolor="white", lw=0.7,
                     label="3-line Taylor-Tail cubic")

    ax2.set_yscale("log")
    ax2.set_ylim(1.0, 320)
    ax2.set_xticks(k_p4)
    ax2.set_xticklabels([r"$k=4$" + "\n" + r"($Q=49$)", r"$k=5$" + "\n" + r"($Q=225$)",
                         r"$k=6$" + "\n" + r"($Q=961$)", r"$k=7$" + "\n" + r"($Q=3969$)"])
    ax2.set_ylabel(r"Orders of magnitude saved ($\Delta\log_{10}\Phi_k$)")
    ax2.set_title(r"(b) Sixth-Moment Parseval Gain over Parseval-4", pad=7)
    ax2.grid(True, axis="y", which="major", alpha=0.55)
    ax2.grid(True, axis="y", which="minor", alpha=0.20)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.96, fontsize=7.6)

    for idx, (bar, val) in enumerate(zip(bars_h, saved_hermite)):
        dx = -0.05 if idx == 3 else 0.0
        ax2.text(bar.get_x() + bar.get_width() / 2 + dx, val * 1.13, f"{val:.2f}",
                 ha="center", va="bottom", fontsize=7.6, color=NAVY, fontweight="bold")
    for idx, (bar, val) in enumerate(zip(bars_t, saved_taylor)):
        dx = 0.07 if idx == 3 else 0.0
        ax2.text(bar.get_x() + bar.get_width() / 2 + dx, val * 1.13, f"{val:.2f}",
                 ha="center", va="bottom", fontsize=7.4, color=TEAL)

    callout = (
        "Hermite Gains vs. Parseval-4:\n"
        r"$k=4$: $3\,400\times$  |  $k=5$: $249\times$" + "\n"
        r"$k=6$: $1.04\times 10^{20}\times$" + "\n"
        r"$k=7$: $1.71\times 10^{107}\times$"
    )
    ax2.text(0.26, 0.56, callout, transform=ax2.transAxes, ha="center", va="center",
             fontsize=6.9, color="#222222",
             bbox=dict(boxstyle="round,pad=0.28", fc=LIGHT_BG, ec=SLATE, lw=0.75, alpha=0.96))

    out = os.path.join(OUT_DIR, "fig3_parseval6_gains.pdf")
    fig.savefig(out, bbox_inches="tight")
    plt.close(fig)
    print("Saved", out)


if __name__ == "__main__":
    make_fig1()
    make_fig2()
    make_fig3()
    print("All 3 mathematical figures regenerated cleanly.")
