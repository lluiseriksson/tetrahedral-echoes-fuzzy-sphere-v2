"""Generate crisp publication-grade vector PDF figures for:
'Tetrahedral Echoes on the Fuzzy Sphere' (ARR-2026-32DEQJM8W59JXSQT v2)
Author: Lluis Eriksson
"""
from __future__ import annotations

import math
import pathlib
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from scipy.optimize import brentq

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 9.5,
    "axes.labelsize": 10,
    "axes.titlesize": 10.5,
    "legend.fontsize": 8.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "axes.grid": True,
    "grid.alpha": 0.25,
    "grid.linestyle": "--",
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})


def A_of_y(y: np.ndarray | float) -> np.ndarray | float:
    z = (np.sin(math.sqrt(3.0) * y) ** 2) / 3.0
    return 512.0 * z**4 - 256.0 * z**3 + 64.0 * z**2


def alpha_of_y(y: np.ndarray | float) -> np.ndarray | float:
    q = np.clip(1.0 - A_of_y(y) / 2.0, -1.0, 1.0)
    return np.arccos(q)


def lam_l(l: int, alpha: np.ndarray | float) -> np.ndarray | float:
    a = np.asarray(alpha, dtype=float)
    out = np.ones_like(a)
    mask = (np.abs(a) > 1e-12) & (np.abs(math.pi - a) > 1e-12)
    out[mask] = np.sin((2 * l + 1) * a[mask]) / ((2 * l + 1) * np.sin(a[mask]))
    return out


def make_fig1(out_dir: pathlib.Path) -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.4, 3.6), constrained_layout=True)

    # Left panel: highest-rank eigenvalue lambda_{2j}(y) and exact connected endpoints y_j
    ys = np.linspace(0.0, 0.55, 1000)
    als = alpha_of_y(ys)
    colors = ["#1f4e79", "#c0392b", "#2e7d32", "#7b2cbf"]
    for j, col in zip([0.5, 1.0, 2.0, 5.0], colors):
        N = int(round(4 * j + 1))
        vals = lam_l(int(round(2 * j)), als)
        ax1.plot(ys, vals, label=rf"$j = {j:g}$ ($N={N}$)", color=col, lw=1.7)
        target = 4.0 * math.sin(math.pi / (2.0 * N)) ** 2
        y_j = brentq(lambda y: float(A_of_y(y)) - target, 0.0, math.pi / (2.0 * math.sqrt(3.0)))
        ax1.plot(y_j, 0.0, "o", color=col, ms=4.5, zorder=5)
    ax1.axhline(0.0, color="black", lw=0.9, ls="-")
    ax1.set_xlim(0.0, 0.55)
    ax1.set_ylim(-0.28, 1.05)
    ax1.set_xlabel(r"Pulse parameter $y$")
    ax1.set_ylabel(r"Highest-rank eigenvalue $\lambda_{2j}(y)$")
    ax1.set_title(r"Connected link-positive endpoints $y_j$")
    ax1.legend(loc="upper right", frameon=True, framealpha=0.92)

    # Right panel: double-scaling convergence to sinc(8 xi^2 u)
    xi = 0.48
    u_cont = np.linspace(0.0, 1.0, 400)
    B = 8.0 * xi**2
    sinc_lim = np.sinc(B * u_cont / math.pi)
    ax2.plot(u_cont, sinc_lim, "k-", lw=2.0, label=r"$\mathrm{sinc}(8\xi^2 u)$ limit")
    markers = [("o", "#1f4e79", 4.5), ("s", "#c0392b", 3.8), ("^", "#2e7d32", 3.2)]
    for N, (mk, col, ms) in zip([21, 41, 81], markers):
        j2 = (N - 1) // 2
        yN = xi / math.sqrt(N)
        alN = float(alpha_of_y(yN))
        ls = np.arange(0, j2 + 1)
        us = (2 * ls + 1) / N
        vals = np.array([float(lam_l(int(l), alN)) for l in ls])
        step = max(1, len(ls) // 16)
        ax2.plot(us[::step], vals[::step], mk, color=col, ms=ms, alpha=0.85, label=rf"$N={N}$")
    ax2.set_xlim(0.0, 1.02)
    ax2.set_ylim(0.45, 1.03)
    ax2.set_xlabel(r"Rank fraction $u = (2\ell + 1)/N$")
    ax2.set_ylabel(r"Eigenvalue $\lambda_\ell(y_N)$")
    ax2.set_title(r"Double scaling at $\xi = 0.48 < \sqrt{\pi/8}$")
    ax2.legend(loc="lower left", frameon=True, framealpha=0.92)

    out_path = out_dir / "fig1_spectrum_and_scaling.pdf"
    fig.savefig(out_path, format="pdf")
    plt.close(fig)
    print(f"Saved {out_path}")


def make_fig2(out_dir: pathlib.Path) -> None:
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.4, 3.6), constrained_layout=True)

    # Left panel: Critical boundary layer N * lambda_{2j}(y_N) -> 3*pi/8 - 2*s
    xi_c = math.sqrt(math.pi / 8.0)
    s_vals = np.linspace(-0.6, 1.5, 200)
    ax1.plot(s_vals, 3.0 * math.pi / 8.0 - 2.0 * s_vals, "k-", lw=2.0,
             label=r"Asymptotic law $\frac{3\pi}{8} - 2s$")
    for N, col, ls in [(21, "#1f4e79", "--"), (81, "#c0392b", "-."), (401, "#2e7d32", ":")]:
        j2 = (N - 1) // 2
        yN = (xi_c / math.sqrt(N)) * (1.0 + s_vals / N)
        alN = alpha_of_y(yN)
        scaled = N * lam_l(j2, alN)
        ax1.plot(s_vals, scaled, ls=ls, color=col, lw=1.6, label=rf"$N = {N}$")
    s0 = 3.0 * math.pi / 16.0
    ax1.axhline(0.0, color="gray", lw=0.8)
    ax1.axvline(s0, color="gray", lw=0.8, ls="--")
    ax1.plot(s0, 0.0, "ko", ms=5, zorder=6)
    ax1.annotate(r"$s = \frac{3\pi}{16}$", xy=(s0, 0.0), xytext=(s0 + 0.14, 0.55),
                 arrowprops=dict(arrowstyle="->", color="black", lw=0.9), fontsize=9)
    ax1.set_xlabel(r"Boundary-layer shift $s$")
    ax1.set_ylabel(r"Scaled top mode $N\,\lambda_{2j}(y_N)$")
    ax1.set_title(r"Critical boundary layer (Prop. 7.3)")
    ax1.legend(loc="upper right", frameon=True, framealpha=0.92)

    # Right panel: Global link-positivity phase diagram & mirror island cutoff (j <= 3 vs j >= 7/2)
    j_grid = np.arange(0.5, 6.5, 0.5)
    conn_top = 1.0 / (4.0 * j_grid + 1.0)
    mir_bot = (4.0 * j_grid) / (4.0 * j_grid + 1.0)
    alpha_max_pi = math.acos(-79.0 / 81.0) / math.pi

    ax2.fill_between(j_grid, 0.0, conn_top, color="#2e7d32", alpha=0.25,
                     label=r"Connected window $[0, \pi/(4j+1)]$")
    ax2.plot(j_grid, conn_top, "o-", color="#2e7d32", ms=4, lw=1.5)
    ax2.fill_between(j_grid, mir_bot, 1.0, color="#1f4e79", alpha=0.20,
                     label=r"Mirror island $[\frac{4j}{4j+1}\pi, \pi]$")
    ax2.plot(j_grid, mir_bot, "s-", color="#1f4e79", ms=4, lw=1.5)

    # Highlight reachable mirror-island segments for j <= 3
    j_reach = j_grid[j_grid <= 3.0]
    ax2.fill_between(j_reach, (4.0 * j_reach) / (4.0 * j_reach + 1.0), alpha_max_pi,
                     color="#d97706", alpha=0.45, label=r"Reachable mirror ($j \leq 3$)")

    ax2.axhline(alpha_max_pi, color="#c0392b", lw=1.8, ls="--",
                label=r"Tetrahedral ceiling $\alpha_{\max}/\pi$")
    ax2.axvline(3.25, color="#c0392b", lw=1.0, ls=":", alpha=0.8)
    ax2.text(1.75, 0.52, r"$j \leq 3$: 1 mirror island", color="#8c4a00", fontsize=8.5, ha="center")
    ax2.text(4.85, 0.52, r"$j \geq 7/2$: connected only", color="#1f4e79", fontsize=8.5, ha="center")

    ax2.set_xlim(0.3, 6.2)
    ax2.set_ylim(0.0, 1.02)
    ax2.set_xticks([0.5, 1, 1.5, 2, 2.5, 3, 3.5, 4, 5, 6])
    ax2.set_xticklabels(["1/2", "1", "3/2", "2", "5/2", "3", "7/2", "4", "5", "6"])
    ax2.set_xlabel(r"Spin $j$")
    ax2.set_ylabel(r"Class angle $\alpha / \pi$")
    ax2.set_title(r"Global link-positivity set $\mathcal{P}_j$ & cutoff")
    ax2.legend(loc="center right", fontsize=7.5, frameon=True, framealpha=0.92, bbox_to_anchor=(1.0, 0.30))

    out_path = out_dir / "fig2_boundary_layer_and_islands.pdf"
    fig.savefig(out_path, format="pdf")
    plt.close(fig)
    print(f"Saved {out_path}")


if __name__ == "__main__":
    root = pathlib.Path(__file__).resolve().parents[1]
    fig_dir = root / "figures"
    fig_dir.mkdir(parents=True, exist_ok=True)
    make_fig1(fig_dir)
    make_fig2(fig_dir)
