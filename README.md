# Sharp bounds on the Eliashberg critical temperature

This paper studies when the normal state of a phonon-mediated pairing model first loses linear stability as it cools. In the linearized isotropic Eliashberg model with zero Coulomb pseudopotential, every probability spectrum on positive frequencies with a finite second moment and every positive coupling gives a single threshold crossing. For the spectral class treated by Kiessling, Altshuler and Yuzbashyan (KAY), this crossing is the onset of normal-state instability. The paper gives a strict upper bound, sharp in the strong-coupling limit, and shows that the single-frequency Einstein spectrum uniquely maximizes the crossing temperature at fixed coupling and second moment. It also proves moment bounds and resolves a finite-dimensional conjecture.

![Finite-cutoff Einstein-spectrum examples and a numerical rendering of the ceiling using an uncertified truncated estimate. These model calculations are not measurements or proof evidence.](paper/figures/results.png)

The spectral results below use zero Coulomb pseudopotential unless stated otherwise.

| Result | Conditions and scope | Status | Where |
| :-- | :-- | :-- | :-- |
| Unique crossing | Probability spectra on $(0,\infty)$ with finite second moment and positive coupling; the normal-state instability interpretation is for the KAY-admissible class | proved | Theorem 4 |
| Strict square-root ceiling | Same spectra and couplings; sharp in the strong-coupling limit for Einstein spectra and for general spectra with finite fourth moment | proved | Theorem 5 |
| Einstein spectrum is optimal | Same spectra, at fixed positive coupling and second moment; equality only for the Einstein spectrum | proved | Theorem 6 |
| Adding spectral weight raises the crossing | A nonzero positive finite measure on $(0,\infty)$ with finite second moment strictly raises the coupling-weighted eigenvalue $\lambda k(P,T)$ at each temperature $T>0$ and the crossing temperature. Here $\lambda$ is the coupling and $k(P,T)$ the top eigenvalue for the normalized spectrum $P$. Adding weight below a single Einstein line instead lowers $k$ after renormalizing the spectrum | proved | Remark 7 |
| Sharp moment bounds | Same spectra and couplings, orders $0\le n\le1$. Sharp as a supremum over Einstein spectra at fixed moment with coupling free; zeroth-moment optimizer values are floating-point illustrations | proved | Theorem 8 |
| Coulomb cutoff bound | Same spectra and couplings; nonnegative pseudopotential with the same positive cutoff applied symmetrically to both frequencies, unchanged mass renormalization, and a nonzero even solution with rescaled gap $\xi\in\ell^2$. Also applies to finite truncations and repulsion whose matrix in the rescaled gap coordinates $\xi$ is positive semidefinite; no existence or uniqueness claim | conditional | Corollary 9 |
| Finite-dimensional KAY conjecture | Every $N\ge1$, positive strictly decreasing transfer sequence and nonzero nonnegative nonincreasing vector; equality only for constant vectors | proved | Theorem 10 |
| Independent Einstein-bound certificates | All positive dimensionless Einstein frequencies; separately checked in Arb and exact rational arithmetic | certified | Appendix E |

Read the [manuscript PDF](paper/main.pdf) or the [LaTeX source](paper/main.tex). The plotted curves use supplied finite-cutoff data. The left panel uses the same truncated estimate as the dashed ceiling curve in the right panel, not the exact constant of Theorem 5(b).

Research record: [Sharp bounds on the Eliashberg critical temperature: a comparison principle, convexity in the spectrum, and the Kiessling-Altshuler-Yuzbashyan conjectures](https://supermatics.io/research/eliashberg-bounds).

This supplement accompanies D. Rens, “Sharp bounds on the Eliashberg critical temperature: a comparison principle, convexity in the spectrum, and the Kiessling-Altshuler-Yuzbashyan conjectures” ([arXiv:2611.20496](https://arxiv.org/abs/2611.20496)). Lean formalizes the finite-dimensional core. Two independent calculations certify the Einstein inequality in Appendix E, one in Arb ball arithmetic and the other over the rationals. The archived supplement is [10.5281/zenodo.24270482](https://doi.org/10.5281/zenodo.24270482).

## Contents

| Files | Contents |
| :-- | :-- |
| `lean/` | The finite-dimensional proofs in Lean 4 (Section 4.1, Table 2 in the manuscript). |
| `certificates/certify_arb.py`, `certificates/receipt-arb.json` | The primary proof of the Einstein inequality in Arb ball arithmetic (Appendix E). |
| `certificates/PROOF-PLAN.md` | The proof plan as it stood before the certificate runs. Appendix E quotes its SHA-256 digest. |
| `certificates/verify_rational.py`, `certificates/receipt-rational.json`, `certificates/RATIONAL-DERIVATION.md` | The independent exact-rational certificate and its derivation (Appendix E). |
| `scripts/values.py` | Generates `values.tex` from the certificate receipts. The readable manuscript already includes these macros. |
| `scripts/curve_data.py`, `data/curve.json` | Floating-point Einstein-spectrum data used in Figure 2. |
| `scripts/fig_curves.py`, `scripts/fig_pieces.py` | Historical curve and exact sign-pattern figure scripts. |
| `scripts/figstyle.py` | Shared fonts, Springer column widths and colours. |
| `scripts/conj3_check.py` | Floating-point and exact-fraction spot checks of the Conjecture 3 theorem on random inputs. |
| `scripts/moment_constant.py`, `data/moment_constant.json` | Floating-point calculations of the zeroth-moment constant $H_0$ in Theorem 8 and the optimal Einstein spectrum, at $N=400$ and $N=800$. |
| `scripts/flatten.py` | Historical single-file journal assembly, not a build entry point for this archive. |
| `paper/` | Standard LaTeX article source, BibTeX database, figure assets and reference PDF. |
| `paper/figures/make_figures.py` | Regenerates the schematic and finite-cutoff figure from the exact operator pattern and `data/curve.json`. |

The floating-point illustrations and spot checks do not enter the proofs. On 9 November 2026, the original journal figure scripts reproduced that submission's figure PDFs byte for byte in the author's environment. That check does not cover the readable figures; Matplotlib versions can order PDF objects differently without changing the figures.

The historical flattener requires the original journal source tree: `main.tex` with one `\input{values.tex}`, the generated `values.tex`, `refs.bib`, `sn-jnl.cls`, `sn-mathphys-num.bst`, the referenced figures, `SUPPLEMENT-README.md`, `SUPPLEMENT-LICENSE` and `../shared/figstyle.py`. That layout and the publisher template files are not in this archive. The manuscript uses the committed figure PDFs and `paper/refs.bib` with standard LaTeX `article` and numeric `natbib` using `unsrtnat`.

## Paper build

The reference build uses the two figure PDFs already in the repository. To redraw them, install the figure dependencies and run from the repository root:

```sh
python -m pip install matplotlib numpy
python paper/figures/make_figures.py
```

The [reference PDF](paper/main.pdf) is 23 pages and 291,023 bytes. It was built from a clean Git archive with Tectonic 0.17.0 and `SOURCE_DATE_EPOCH=1795996800`. See [BUILD.md](BUILD.md) for the SHA-256 digest and the clean archive rebuild and byte comparison, and [CHANGES-READABLE.md](CHANGES-READABLE.md) for the statement comparison against the 21-page arXiv:2611.20496 baseline.

## Lean

Requires [elan](https://github.com/leanprover/elan). From `lean/`:

```
lake exe cache get              # downloads the Mathlib build cache
lake build                      # builds the library KayProof
lake env lean AxiomCheck.lean   # prints the axioms of every theorem in Table 2
```

The build uses Lean v4.35.0 and Mathlib v4.35.0. `KayProof/Defs.lean` defines the truncated matrix and its quadratic form, the Rayleigh supremum `kappa`, and the kernels. It also defines the cone and the Conjecture 3 forms. The theorems are in `Rayleigh.lean`, `Cone.lean`, `Mu.lean`, `Comparison.lean` and `Conj3.lean`.

On 9 November 2026 the Lean build finished with linter and deprecation warnings only. The sources used no `sorry`, `admit`, new `axiom` declarations or `native_decide`. All 16 theorems of Table 2 reported the same dependencies: `propext`, `Classical.choice` and `Quot.sound`.

## Certificates

Python 3.11 or later with `numpy` and `python-flint==0.9.0` (FLINT 3.6.0). From `certificates/`:

```
python certify_arb.py --out receipt-arb.json   # prints PASS, about 2 s
python verify_rational.py                      # prints PASS, under 1 s
```

Each script exits with status 0 only when all its inequalities hold. Floating-point linear algebra proposes trial vectors and Cholesky or Gram factors. The scripts convert those objects to exact dyadic or rational data and decide the inequalities in ball or exact rational arithmetic.

On 9 November 2026 both certificates passed from a clean copy on arm64 macOS with Python 3.12, NumPy 2.5.4 and python-flint 0.9.0. The last digits of the trial data differed from the archived values. The accepted inequalities are independent of those platform differences.

## Licence

Apache License 2.0 ([`LICENSE`](LICENSE)) applies to the supplement's code, Lean sources, data and supporting documentation. The licence metadata describes that software supplement; it does not grant a licence for the manuscript or cited works. No Springer class or bibliography style is distributed with this archive.

## How to cite

[![DOI](https://zenodo.org/badge/DOI/10.48550/arXiv.2611.20496.svg)](https://doi.org/10.48550/arXiv.2611.20496)

For citation, see the associated records: [Sharp bounds on the Eliashberg critical temperature: a comparison principle, convexity in the spectrum, and the Kiessling-Altshuler-Yuzbashyan conjectures](https://doi.org/10.48550/arXiv.2611.20496); [Supplement to 'Sharp bounds on the Eliashberg critical temperature': Lean formalization, computer-assisted certificates and scripts](https://doi.org/10.5281/zenodo.24270482).

See [CITATION.cff](CITATION.cff) for citation metadata.
