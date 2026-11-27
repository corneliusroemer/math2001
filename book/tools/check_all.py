"""Build the book and diff every included section against the published HTML.

usage: check_all.py [--no-build] [--out DIR]   -> prints one line per .inc with diff size
"""
import re, subprocess, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PY = sys.executable
out = Path(sys.argv[sys.argv.index("--out") + 1]) if "--out" in sys.argv else ROOT / "_build/html"
if "--no-build" not in sys.argv:
    r = subprocess.run([str(ROOT.parent / ".venv/bin/sphinx-build"), "-q", "-b", "html", "-d", str(out.parent / ("doctrees-" + out.name)),
                        str(ROOT / "source"), str(out)], capture_output=True, text=True)
    warns = [l for l in r.stderr.splitlines() if "isn't included in any toctree" not in l]
    if r.returncode != 0:
        sys.exit("build failed:\n" + r.stderr[-3000:])
    print(f"build: {len(warns)} warnings")
    for w in warns[:30]:
        print("  " + w.replace(str(ROOT / 'source') + '/', ''))
total = 0
for rst in sorted((ROOT / "source").glob("*.rst")):
    incs = re.findall(r"^\.\. include:: (\S+)", rst.read_text(), re.M)
    pages = [(rst.stem, i) for i in range(1, len(incs) + 1)] if len(incs) > 1 else [(rst.stem, None)]
    for (doc, idx), inc in zip(pages, incs or [None]):
        args = [PY, str(ROOT / "tools/compare.py"), str(ROOT.parent / "html"), str(out), doc + ".html"]
        if idx is not None:
            args.append(str(idx))
        r = subprocess.run(args, capture_output=True, text=True)
        n = sum(1 for l in r.stdout.splitlines() if l[:1] in "+-" and not l.startswith(("+++", "---")))
        total += n
        print(f"{'OK  ' if r.returncode == 0 else 'DIFF'} {n:5d}  {inc or doc}")
print(f"total changed lines: {total}")
