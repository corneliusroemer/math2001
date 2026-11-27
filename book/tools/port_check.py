"""Check a port of an upstream commit that edited the published html/ directly.

usage: port_check.py SHA

Builds the current source and compares (articleBody, normalized as in compare.py) every
html/*.html page that SHA touched against that page as of SHA in git.  Because the source
reproduces html/ exactly, a correct port of all upstream commits up to and including SHA
leaves no diff.  Exit 0 iff every touched page matches.
"""
import difflib, subprocess, sys, tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import compare  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent
sha = sys.argv[1]
git = lambda *a: subprocess.run(["git", "-C", str(ROOT), *a], capture_output=True, check=True).stdout
pages = [f[len("html/"):] for f in git("diff-tree", "--no-commit-id", "--name-only", "-r", sha).decode().split()
         if f.startswith("html/") and f.endswith(".html")]
others = [f for f in git("diff-tree", "--no-commit-id", "--name-only", "-r", sha).decode().split()
          if not f.startswith("html/")]
if others:
    print("non-html files in this commit (apply with `git show SHA -- <files> | git apply`):", *others)
out = ROOT / "_build/port_check"
r = subprocess.run([str(ROOT.parent / ".venv/bin/sphinx-build"), "-q", "-b", "html", "-d", str(ROOT / "_build/port_doctrees"),
                    str(ROOT / "source"), str(out)], capture_output=True, text=True)
warns = [l for l in r.stderr.splitlines() if "toctree" not in l and "pkg_resources" not in l and l.strip()]
if r.returncode or warns:
    print("BUILD PROBLEMS:\n" + "\n".join(warns[-20:]))
ok = not r.returncode and not warns
with tempfile.TemporaryDirectory() as td:
    ref = Path(td)
    (ref / "objects.inv").write_bytes(git("show", f"{sha}:html/objects.inv"))
    for page in pages:
        (ref / page).write_bytes(git("show", f"{sha}:html/{page}"))
        a = compare.tokens(compare.pick(compare.body(ref, page), None), page, compare.inventory(ref))
        b = compare.tokens(compare.pick(compare.body(out, page), None), page, compare.inventory(out))
        d = list(difflib.unified_diff(a, b, f"upstream {sha[:8]}", "rebuilt", n=3, lineterm=""))
        print(f"{'MATCH' if not d else 'DIFF '} {page}")
        if d:
            ok = False
            print("\n".join(d[:200]))
sys.exit(0 if ok else 1)
