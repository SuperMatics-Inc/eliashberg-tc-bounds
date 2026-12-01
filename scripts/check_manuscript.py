"""Compare the shipped manuscript with the supplied arXiv TeX source."""

import argparse
from collections import Counter
from pathlib import Path
import re


ENVS = rb"theorem|lemma|proposition|corollary|conjecture|definition|remark|proof"
ENV = re.compile(rb"\\begin\{(" + ENVS + rb")\}(\[[^\]]*\])?(.*?)\\end\{\1\}", re.S)
REF = re.compile(rb"\\(?:label|ref|eqref|autoref)\s*\{[^}]*\}")
DISCLOSURE = re.compile(rb"^This research used large language models[^\r\n]*", re.M)
DECLARATIONS = re.compile(rb"\\section\*\{Declarations\}(.*?)\\(?:begin\{appendices\}|appendix)", re.S)


def normalize(part):
    return b" ".join(REF.sub(b"", part or b"").split())


def environments(source):
    return Counter((m[1], normalize(m[2]), normalize(m[3])) for m in ENV.finditer(source))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("baseline_tex", type=Path, help="main.tex from arXiv:2611.20496")
    args = parser.parse_args()
    shipped_tex = Path(__file__).resolve().parents[1] / "paper" / "main.tex"
    base, new = args.baseline_tex.read_bytes(), shipped_tex.read_bytes()

    a, b = environments(base), environments(new)
    missing, added = a - b, b - a
    print("environment counts", a.total(), b.total())
    print("full multiset identical", a == b)
    print("only original/new", missing.total(), added.total())
    if a != b or a.total() != 29:
        for side, delta in (("original", missing), ("shipped", added)):
            for (kind, title, body), count in delta.items():
                print(f"{side} only ({count}):", kind, title, body)
        raise SystemExit("Expected 29 matching theorem-like environments")

    old_disclosure, new_disclosure = DISCLOSURE.search(base), DISCLOSURE.search(new)
    if not old_disclosure or not new_disclosure or old_disclosure[0] != new_disclosure[0]:
        raise SystemExit("Disclosure is missing or differs from the baseline")
    old_decls, new_decls = DECLARATIONS.search(base), DECLARATIONS.search(new)
    if not old_decls or not new_decls or old_decls[1] != new_decls[1]:
        raise SystemExit("Declarations are missing or differ from the baseline")
    if new_decls[1].count(rb"\bmhead{") != 8:
        raise SystemExit("Expected eight declaration blocks")
    print("byte-identical disclosure and declaration blocks: 1 + 8")


if __name__ == "__main__":
    main()
