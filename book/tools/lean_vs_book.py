"""Find Lean statements in the book that differ from the exercise files.

For every section file book/source/chNN_X/NN_Y.inc with a matching Math2001/NN_X/NN_Y.lean,
compare the signatures (text up to `:=`, whitespace-normalised) of every example/theorem/lemma
in the book's lean code blocks with those in the .lean file. Prints book statements that have
no exact counterpart, next to the closest .lean statement.
"""
import difflib, re, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)?(example|theorem|lemma)\b", re.M)


def sigs(text):
    out = []
    for m in DECL.finditer(text):
        rest = text[m.start():]
        end = rest.find(":=")
        if end < 0:
            continue
        out.append(" ".join(rest[:end].split()))
    return out


def book_code(inc):
    blocks, cur, ind = [], None, None
    for line in inc.read_text().split("\n"):
        s = line.lstrip()
        if s.startswith(".. code-block:: lean"):
            cur, ind = [], len(line) - len(s)
            continue
        if cur is not None:
            if s and len(line) - len(s) <= ind:
                blocks.append("\n".join(cur)); cur = None
            else:
                cur.append(line)
    if cur is not None:
        blocks.append("\n".join(cur))
    import textwrap
    return "\n".join(textwrap.dedent(b) for b in blocks)


n = 0
for inc in sorted((ROOT / "book/source").glob("ch*/*.inc")):
    chap = inc.parent.name[2:]  # ch01_Proofs_by_Calculation -> 01_Proofs_by_Calculation
    lean = ROOT / "Math2001" / chap / (inc.stem + ".lean")
    if not lean.exists():
        continue
    L = sigs(lean.read_text())
    for s in sigs(book_code(inc)):
        if s in L:
            continue
        best = difflib.get_close_matches(s, L, n=1, cutoff=0.6)
        n += 1
        print(f"{inc.relative_to(ROOT / 'book/source')}\n  book: {s}\n  lean: {best[0] if best else '(no close match)'}\n")
print(f"{n} book statements without an exact counterpart", file=sys.stderr)
