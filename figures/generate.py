"""Render the two figures used in the README."""

from math import cbrt, sqrt
from pathlib import Path

import matplotlib

matplotlib.use("Agg")

import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
from matplotlib.patches import Polygon


OUTPUT = Path(__file__).resolve().parent
INK = "#182640"
MUTED = "#465871"
GRID = "#d6e0ed"
PAPER = "#f8fafc"
BLUE = "#254fb4"
TEAL = "#007e73"
RUST = "#aa4630"

plt.rcParams.update({
    "font.family": "DejaVu Sans",
    "font.size": 12,
    "text.color": INK,
    "axes.labelcolor": INK,
    "xtick.color": MUTED,
    "ytick.color": MUTED,
    "figure.facecolor": PAPER,
})


def floor_cuberoot(n: int) -> int:
    root = round(cbrt(n))
    return root - (root**3 > n)


def windmill_ratio(k: int) -> float:
    r = floor_cuberoot(k // 4)
    score = (k - r) / (2 * r + 2) + (2 * r + 1) * sqrt(2 * (k - r) / (2 * r + 2))
    return score / k**(2 / 3)


def bipartite_ratio(k: int) -> float:
    t = floor_cuberoot(k)
    low_degree = t + 1
    high_degree = k - t + 1
    score = (k - t) / low_degree + t / high_degree
    score += 2 * t * (k - t) / sqrt(low_degree * high_degree)
    return score / k**(2 / 3)


def plot_randic_ratios() -> None:
    k_values = [10**power for power in range(2, 7)]
    figure, axes = plt.subplots(figsize=(8.5, 4.3))
    figure.subplots_adjust(left=0.115, right=0.962, bottom=0.16, top=0.81)
    figure.text(0.115, 0.925, "The Randić ratio at large matching sizes", fontsize=19, weight="bold")
    figure.text(0.115, 0.86, "Points show values for the two constructions in the proof", color=MUTED)

    axes.set_xscale("log")
    axes.set_xlim(0.75, 2.1e6)
    axes.set_ylim(0.82, 3.19)
    axes.set_xticks([1, 100, 10_000, 1_000_000], ["1", "100", "10,000", "1,000,000"])
    axes.set_yticks([1, 1.5, 2, 2.5, 3], ["1", "1.5", "2", "2.5", "3"])
    axes.minorticks_off()
    axes.tick_params(length=0, pad=7)
    axes.set_xlabel("Matching size $k$ (log scale)", labelpad=9)
    axes.set_ylabel(r"Randić ratio  $R(G)/k^{2/3}$", labelpad=9)
    axes.set_axisbelow(True)
    axes.grid(axis="y", color=GRID, linewidth=0.7)
    for spine in axes.spines.values():
        spine.set_visible(False)

    general_limit = 3 / cbrt(2)
    axes.axhline(general_limit, color=BLUE, linestyle=(0, (3, 3)), linewidth=1.15, alpha=0.7)
    axes.axhline(3, color=TEAL, linestyle=(0, (3, 3)), linewidth=1.15, alpha=0.7)
    axes.axhline(1, color=RUST, linestyle=(0, (3, 3)), linewidth=1.15, alpha=0.55)
    axes.plot(
        k_values, [windmill_ratio(k) for k in k_values],
        color=BLUE, linewidth=2.2, marker="o", markersize=6,
    )
    axes.plot(
        k_values, [bipartite_ratio(k) for k in k_values],
        color=TEAL, linewidth=2.2, marker="s", markersize=5.5,
    )
    axes.plot(1, 1, marker="D", color=RUST, markersize=7)

    axes.text(1.1, 3.055, "Bipartite limit  3", color=TEAL, weight="bold")
    axes.text(1.1, general_limit - 0.19, r"General limit  $3/\sqrt[3]{2} \approx 2.381$", color=BLUE)
    axes.text(1.4, 1.085, "Single edge", color=RUST, fontsize=11)
    axes.text(1.4e6, 1.085, "Uniform lower bound  1", color=RUST, ha="right", fontsize=11)

    figure.savefig(OUTPUT / "randic-limits.png", dpi=180)
    plt.close(figure)


def segment(axes, p, q, **style) -> None:
    axes.plot((p[0], q[0]), (p[1], q[1]), solid_capstyle="round", **style)


def draw_cube(axes, keep_both: bool) -> None:
    front = [(0, 0), (2.45, 0), (2.45, 1.62), (0, 1.62)]
    rear = [(x + 0.88, y + 0.63) for x, y in front]
    crossing_edges = {2, 3} if keep_both else {0, 1, 3}

    if keep_both:
        face = [front[3], front[2], rear[2], rear[3]]
        axes.add_patch(Polygon(face, facecolor="#f9d6c9", edgecolor="none"))

    for layer in (rear, front):
        for i in range(4):
            segment(axes, layer[i], layer[(i + 1) % 4], color=GRID, linewidth=1.4)
        segment(axes, layer[2], layer[3], color=BLUE, linewidth=3.2, zorder=4)

    for i, (p, q) in enumerate(zip(front, rear)):
        if i in crossing_edges:
            segment(axes, p, q, color=TEAL, linewidth=3.2, zorder=4)
        else:
            segment(axes, p, q, color="#9aabc0", linewidth=1.5, linestyle=(0, (2, 3)))
    for layer in (rear, front):
        x, y = zip(*layer)
        axes.scatter(x, y, s=27, color=INK, edgecolor="white", linewidth=0.7, zorder=5)

    if keep_both:
        axes.text(1.66, 1.92, "4-cycle", color=RUST, ha="center", va="center", weight="bold")
    else:
        axes.plot(2.89, 1.935, marker="x", color=RUST, markersize=10, markeredgewidth=2.3, zorder=5)

    title = "Keep both top crossings" if keep_both else "Omit one top crossing"
    caption = "The highlighted square closes" if keep_both else "Three crossing edges can stay"
    axes.set_title(title, weight="bold", fontsize=13, pad=6)
    axes.text(1.665, -0.38, caption, color=MUTED, ha="center", va="center", fontsize=11)
    axes.set_xlim(-0.25, 3.58)
    axes.set_ylim(-0.58, 2.47)
    axes.set_aspect("equal")
    axes.axis("off")


def plot_cube_crossings() -> None:
    figure, panels = plt.subplots(1, 2, figsize=(8.5, 3.8))
    figure.subplots_adjust(left=0.044, right=0.956, bottom=0.17, top=0.77, wspace=0.17)
    figure.text(0.06, 0.906, "One shared edge rules out one crossing", fontsize=19, weight="bold")
    draw_cube(panels[0], keep_both=True)
    draw_cube(panels[1], keep_both=False)

    legend = [
        Line2D([], [], color=BLUE, linewidth=3, label="Shared layer edge"),
        Line2D([], [], color=TEAL, linewidth=3, label="Crossing edge"),
        Line2D([], [], color="#9aabc0", linestyle=":", linewidth=2, label="Unused crossing"),
    ]
    figure.legend(handles=legend, loc="lower center", bbox_to_anchor=(0.5, 0.022), ncol=3,
                  frameon=False, fontsize=11, labelcolor=MUTED)
    figure.savefig(OUTPUT / "cube-crossings.png", dpi=180)
    plt.close(figure)


if __name__ == "__main__":
    plot_randic_ratios()
    plot_cube_crossings()
