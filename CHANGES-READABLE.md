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

## Statement corrections

None. The two Coulomb summary rows now state the hypotheses already used in Corollary 9. No theorem, corollary or proof was changed and no README erratum is needed.

## Build record

The original arXiv:2611.20496 source bundle compiled to 21 pages, and the previous readable revision compiled to 25 pages. The standard LaTeX article compiles to 23 pages and 291,023 bytes. The tracked PDF (`paper/main.pdf`) was built from a clean Git archive. Its SHA-256 is:

```text
0583e72cc6966c0625f75f5b4cfb44b0824f52fad46901f7c1a312b090d0f301
```

Tectonic 0.17.0 compiled `paper/main.tex` with `SOURCE_DATE_EPOCH=1795996800` and `--keep-logs`. The build exited 0 with no warnings, underfull or overfull boxes, or undefined references or citations.
All 23 pages were rendered at 2× and inspected. The figures are on pages 8 and 9, and all five tables and figures have prose references.

## Verbatim statement check

This supplement's `origin/main` at `25206c85b945f7420ca8cef2121fcc113219cc19` has no manuscript source: `git cat-file -e origin/main:paper/main.tex` and the equivalent `_readable/paper/main.tex` lookup both exited 128. The exact comparison uses the cached source bundle for arXiv:2611.20496. It compares complete theorem-like environments as a multiset, including optional titles and proofs, after removing only labels and reference commands and normalizing whitespace.

Command:

```sh
python - <<'PY'
from collections import Counter
from pathlib import Path
import re
import subprocess

base = Path('D:/dev/.cache/paperpipe/papers/arxiv_2611.20496/source/arxiv-src/main.tex').read_bytes()
new = Path('paper/main.tex').read_bytes()
previous = subprocess.check_output(['git', '-C', '.', 'show', '64afc1f30d6d233c9006328b15c0ecabd33767cb:paper/main.tex'])
envs = rb'theorem|lemma|proposition|corollary|conjecture|definition|remark|proof'
pattern = re.compile(rb'\\begin\{(' + envs + rb')\}(\[[^\]]*\])?(.*?)\\end\{\1\}', re.S)
refs = re.compile(rb'\\(?:label|ref|eqref|autoref)\s*\{[^}]*\}')

def norm(part):
    return b' '.join(refs.sub(b'', part or b'').split())

def extract(source):
    return Counter((m[1], norm(m[2]), norm(m[3])) for m in pattern.finditer(source))

a, b = extract(base), extract(new)
print('environment counts', a.total(), b.total())
print('full multiset identical', a == b)
print('only original/new', (a - b).total(), (b - a).total())
assert a == b and a.total() == 29
assert pattern.findall(previous) == pattern.findall(new)
print('raw statement and proof environments unchanged from previous readable revision:', len(pattern.findall(new)))

llm = re.compile(rb'^This research used large language models[^\r\n]*', re.M)
decl = re.compile(rb'\\section\*\{Declarations\}(.*?)\\(?:begin\{appendices\}|appendix)', re.S)
assert llm.search(base)[0] == llm.search(previous)[0] == llm.search(new)[0]
assert decl.search(base)[1] == decl.search(previous)[1] == decl.search(new)[1]
assert decl.search(new)[1].count(rb'\bmhead{') == 8
print('byte-identical disclosure and declaration blocks: 1 + 8')
PY
```

Output:

```text
environment counts 29 29
full multiset identical True
only original/new 0 0
raw statement and proof environments unchanged from previous readable revision: 29
byte-identical disclosure and declaration blocks: 1 + 8
```
