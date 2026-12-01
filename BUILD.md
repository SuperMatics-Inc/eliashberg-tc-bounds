# Reproduce the readable manuscript

Reference: [`paper/main.pdf`](paper/main.pdf), 23 pages, 291,427 bytes, built with Tectonic 0.17.0 and `SOURCE_DATE_EPOCH=1795996800` (2026-11-30 00:00:00 UTC).

```text
b183210a0a44a1efc22d726ad550f224faa826a01cfac39c67f5165bcd5fddb0
```

From the repository root, verify the archive manifest and rebuild into a separate directory so the committed PDF remains available for comparison:

```sh
set -e
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
git archive --format=tar HEAD > "$build/source.tar"
mkdir "$build/source" "$build/output"
tar -xf "$build/source.tar" -C "$build/source"
cd "$build/source"
python - <<'PY'
from hashlib import sha256
from pathlib import Path

manifest = Path('MANIFEST.sha256')
rows = [line.split('  ', 1) for line in manifest.read_text(encoding='utf-8').splitlines()]
entries = {name: digest for digest, name in rows}
assert len(rows) == len(entries), 'duplicate manifest path'
paths = {p.as_posix() for p in Path('.').rglob('*') if p.is_file() and p != manifest}
assert paths == entries.keys(), 'manifest path mismatch'
for name, digest in entries.items():
    assert sha256(Path(name).read_bytes()).hexdigest() == digest, name
PY
SOURCE_DATE_EPOCH=1795996800 tectonic -X compile paper/main.tex --keep-logs --outdir "$build/output"
cmp paper/main.pdf "$build/output/main.pdf"
```

The manuscript uses the standard LaTeX `article` class, `amsmath`, `amsthm`, and numeric `natbib`. Tectonic runs BibTeX on `paper/refs.bib` with `unsrtnat` from its TeX bundle. The two figure PDFs are committed inputs. No publisher class, publisher `.bst`, prebuilt `.bbl`, `values.tex` or historical flattener is required. If the Windows Tectonic binary reports a missing Fontconfig configuration, set `FONTCONFIG_FILE` to an existing `fonts.conf` before running the build.

The manifest covers every tracked file, including `paper/main.pdf`, except itself. It does not cover local `_readable/` scratch files. CI builds the clean archive on Linux and checks the manifest and LaTeX diagnostics. The reference byte comparison above was verified with the Windows Tectonic 0.17.0 build.

To audit statement fidelity, pass the extracted arXiv:2611.20496 `main.tex` to `python scripts/check_manuscript.py`. The audit compares it with the shipped source and does not need Git history. See [CHANGES-READABLE.md](CHANGES-READABLE.md) for the command and baseline receipt.
