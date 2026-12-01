"""Build manuscript figures from the repository's exact data and operator pattern."""

from __future__ import annotations

import json
import sys
from pathlib import Path

import matplotlib.pyplot as plt
import numpy as np
from matplotlib.patches import Rectangle

SCRIPT_DIR = Path(__file__).resolve().parent
REPO = SCRIPT_DIR.parents[1]
sys.path.insert(0, str(REPO / "scripts"))

from figstyle import PALETTE, figure, save, use  # noqa: E402

DATA_PATH = REPO / "data" / "curve.json"
N_CELLS = 10
TRANSFER = 3


def _save_with_png(fig, stem: Path, *, dpi: int = 240) -> None:
    fig.savefig(stem.with_suffix(".png"), dpi=dpi)
    save(fig, stem)


def make_operator_schematic() -> None:
    """Illustrate the exact matrix sign pattern in the definition of $M_j$."""
    n = np.arange(N_CELLS)
    distance = np.abs(n[:, None] - n[None, :])
    toeplitz = (distance == TRANSFER).astype(int)
    hankel = ((n[:, None] + n[None, :] + 1) == TRANSFER).astype(int)
    diagonal = -np.diag((n >= TRANSFER).astype(int))
    total = toeplitz + hankel + diagonal
    positive = {"facecolor": PALETTE["ours"], "edgecolor": "none"}
    negative = {
        "facecolor": PALETTE["alt4"],
        "edgecolor": "black",
        "linewidth": 0,
        "hatch": "/////",
    }
    fig, axes = figure("springer", "double", aspect=0.27, ncols=4)
    panels = [
        (toeplitz, r"$T_j$: transfer $|n-m|=j$"),
        (hankel, r"$H_j$: $n+m+1=j$"),
        (diagonal, r"$-D_j$: diagonal, $n\geq j$"),
        (total, r"$M_j=T_j+H_j-D_j$"),
    ]
    for ax, (matrix, title) in zip(axes, panels, strict=True):
        for row, col in zip(*np.nonzero(matrix), strict=True):
            ax.add_patch(
                Rectangle(
                    (col - 0.5, row - 0.5),
                    1,
                    1,
                    **(positive if matrix[row, col] > 0 else negative),
                )
            )
        ax.set_xlim(-0.5, N_CELLS - 0.5)
        ax.set_ylim(N_CELLS - 0.5, -0.5)
        ax.set_aspect("equal")
        ax.set_xticks(np.arange(-0.5, N_CELLS, 1), minor=True)
        ax.set_yticks(np.arange(-0.5, N_CELLS, 1), minor=True)
        ax.grid(which="minor", color=PALETTE["muted"], lw=0.25)
        ax.tick_params(which="minor", length=0)
        ax.set_xticks([0, TRANSFER, N_CELLS - 1])
        ax.set_yticks([0, TRANSFER, N_CELLS - 1])
        ax.set_xlabel(r"$m$")
        ax.set_title(title, pad=3)
        for side in ("top", "right"):
            ax.spines[side].set_visible(True)
    axes[0].set_ylabel(r"$n$")
    _save_with_png(fig, SCRIPT_DIR / "pieces")


def make_data_figures() -> None:
    """Plot the finite-cutoff Einstein rows and a numerical rendering of the ceiling."""
    source = json.loads(DATA_PATH.read_text(encoding="utf-8"))
    rows = source["rows"]
    phi = np.asarray([row["v"] for row in rows], dtype=float)
    ratio = np.asarray([row["ratio"] for row in rows], dtype=float)
    h = np.asarray([row["h"] for row in rows], dtype=float)
    g_estimate = float(source["g_float_N3000"])

    coupling = 1.0 / h
    tc_over_frequency = 1.0 / (2.0 * np.pi * phi)
    order = np.argsort(coupling)
    fig, axes = figure("springer", "double", aspect=0.45, ncols=2)
    axes[0].plot(phi, ratio, color=PALETTE["ours"])
    axes[0].axhline(1.0, color=PALETTE["reference"], lw=0.6, ls="--")
    axes[0].set_xscale("log")
    axes[0].set_xlabel(r"Dimensionless frequency $\varpi$")
    axes[0].set_ylabel(r"$h^{(N)}(\varpi)/(g_{\mathrm{float},N=3000}\,\varpi^2)$")
    axes[0].set_ylim(0, 1.08)
    axes[1].plot(
        coupling[order],
        tc_over_frequency[order],
        color=PALETTE["ours"],
        label="Finite-cutoff result",
    )
    axes[1].plot(
        coupling[order],
        np.sqrt(g_estimate * coupling[order]) / (2.0 * np.pi),
        color=PALETTE["reference"],
        lw=0.6,
        ls="--",
        label=r"Ceiling (truncated $g$)",
    )
    axes[1].set_xscale("log")
    axes[1].set_xlabel(r"Coupling $\lambda$")
    axes[1].set_ylabel(r"$T_c/\Omega$")
    axes[1].legend(loc="upper left")
    _save_with_png(fig, SCRIPT_DIR / "results", dpi=190)


def main() -> None:
    use()
    make_operator_schematic()
    make_data_figures()


if __name__ == "__main__":
    main()
