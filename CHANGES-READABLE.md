# Readable revision

## Summary

- Added a plain-language Overview and an explicit scope statement after the abstract, plus a results-at-a-glance table that retains the hypotheses and status qualifiers.
- Figure 1 (`paper/figures/pieces.pdf`, `.png`, `.svg`) diagrams the exact transfer-operator sign pattern in Eq. `eq:Mj` of `paper/main.tex`, for transfer 3 and the first ten frequencies. No numerical data are used.
- Figure 2 (`paper/figures/results.pdf`, `.png`, `.svg`) uses the finite-cutoff rows and the uncertified `g_float_N3000` from `data/curve.json`. Its left panel uses that estimate for normalization, and its right panel uses it to render the exact Einstein formula in Theorem 5(b). Neither panel is a measurement or proof evidence. The README uses this 1090 by 522 pixel figure. Both figures use `paper/figures/make_figures.py`.
- The operator reduction and proofs are in Appendices A through E. The basic-operator lemma moved verbatim to Appendix B beside its proof. Its original number and the existing theorem references are preserved. The main text still defines the truncation and eigenvalue notation before use. The cone definitions precede their use in Section 2.1, and the Overview gives the paper's organisation.
- Uses standard LaTeX `article`, `amsmath`, `amsthm` and numeric `natbib` with `unsrtnat`. The archive does not include Springer template files or a generated bibliography. All 25 references retain their keys and citation order.
- Set both figures immediately after their introductory paragraphs, keep the Lean table with its caption, and avoid a final page with only three references. The appendix lemma heading stays with its statement.
- The results tables specify positive-frequency support, the zero-Coulomb setting, the strong-coupling limit for sharpness, and the hypotheses of the conditional Coulomb bound. The Coulomb row specifies the same positive cutoff on both frequencies and positive semidefiniteness of the repulsion matrix in the rescaled gap coordinates $\xi$, as in Corollary 9. The spectral-weight row distinguishes the strict increase of $\lambda k(P,T)$ and the crossing temperature from the behavior of $k(P,T)$. The main text gives a lower-frequency Einstein addition for which the normalized eigenvalue decreases.
- Corrected the Lean references to Section 4.1 and Table 2 in the earlier readable revision. The manuscript and citation email are `davisrens@gmail.com`.
- The eight declaration blocks and the large-language-model disclosure match the cached arXiv source byte for byte.
- The certified Region II margin is reported as at least 3.95% in the prose and Table E1, rounded down from about 3.95623752538% at `[1/4, 277873/1048576]`. This corrects the inherited rounding of the reported margin, not the theorem, certificate code or receipts. All five digests printed in the manuscript still match the CI pins and certificate files; CI assertions are unchanged.
- The source, bibliography database, figure inputs and reference PDF are tracked under `paper/`; `_readable/` is scratch only. The November 9 byte-for-byte claim concerns the original journal figures, not the readable figures. The README distinguishes the historical flattener's unavailable inputs from the clean archive build. The licence metadata describes the software supplement, not a grant for the preprint.
- Restored even gap symmetry $\Delta_{-n-1}=\Delta_n$ and the non-negative Matsubara domain before $w_n$, $A_n$, and Eqs. (5) to (7). The full equations still run over all integer Matsubara indices. The reduced norm, transfer matrices and Figure 1 use positive frequencies; the finite forms explicitly use coordinates $0$ through $N-1$.
- Checked the remaining indexed equations: Appendix A states the same restriction; the comparison, Coulomb and Einstein-certificate arguments use the reduced operator on $\ell^2(\mathbb N_0)$ or its first $N$ coordinates. Moment orders and transfer labels are not Matsubara indices. No formula or hypothesis in a statement or proof environment needed changing.

## Statement corrections

None. The positive-frequency restriction restores the domain of the reduced equations outside the theorem-like environments. The two Coulomb summary rows state the hypotheses already used in Corollary 9. No theorem, corollary or proof was changed and no README erratum is needed.

## Build record

The original arXiv:2611.20496 source bundle compiled to 21 pages. An earlier readable version compiled to 25 pages; the reviewed parent and final standard LaTeX article both compile to 23 pages. The tracked PDF (`paper/main.pdf`) is 291,427 bytes and rebuilds byte for byte from a clean Git archive. Its SHA-256 is:

```text
b183210a0a44a1efc22d726ad550f224faa826a01cfac39c67f5165bcd5fddb0
```

Tectonic 0.17.0 compiled `paper/main.tex` with `SOURCE_DATE_EPOCH=1795996800` and `--keep-logs`. The build exited 0 with no LaTeX or BibTeX warnings, underfull or overfull boxes, or undefined references or citations. The Windows Fontconfig diagnostic did not affect the result.
All 23 pages were rendered at 2× and inspected. The figures are on pages 8 and 9, and all five tables and figures have prose references.

## Verbatim statement check

The supplement's `origin/main` at `25206c85b945f7420ca8cef2121fcc113219cc19` has no manuscript TeX. Pass `main.tex` from the arXiv:2611.20496 source bundle to the audit; the baseline file used for the receipt below has SHA-256 `c874f2e5f3d2c0a523d8b0e4c5383add7ec3c06b4f1f8ac8048aeed74a63e220`. The script compares it directly with the shipped `paper/main.tex`. It compares complete theorem-like environments as a multiset, including optional titles and proofs, after removing only labels and reference commands and normalizing whitespace. The disclosure and declaration blocks are compared byte for byte.

From a clone or extracted archive, run with Python 3.11 or newer and substitute the path to your extracted baseline file:

```sh
python scripts/check_manuscript.py /path/to/arxiv-src/main.tex
```

Output:

```text
environment counts 29 29
full multiset identical True
only original/new 0 0
byte-identical disclosure and declaration blocks: 1 + 8
```

All 29 raw environments also match the reviewed parent (`1d983dd9bdda2d9cb802dff0e3e3cee33eaac3e1`).

Historical receipt only: the r3 review also matched all 29 raw statement and proof environments and the disclosure and declarations against `64afc1f30d6d233c9006328b15c0ecabd33767cb`. That commit was intentionally excluded from the publication history; the audit does not use it or require Git.
