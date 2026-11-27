# Sphinx source for *The Mechanics of Proof*

Sphinx/reST source for the book. [`../html`](../html) is generated from it: after editing the
source, run `make html` and copy `_build/html/` over `../html/`.

Upstream (hrmacbeth/math2001) publishes only the rendered HTML and the top-level `.rst` files
(in `html/_sources`). The 43 section files (`source/chNN_*/*.inc`, `source/Homework/hw0.inc`)
that those files `.. include::` were reconstructed from the HTML, and errata were then applied to
the source (see the git log).

## Build

```sh
uv venv --python 3.11 .venv && uv pip install --python .venv/bin/python -r requirements.txt
make html SPHINXBUILD=.venv/bin/sphinx-build        # -> _build/html
make latexpdf SPHINXBUILD=.venv/bin/sphinx-build    # -> _build/latex/mechanics_of_proof.pdf
```

The PDF needs XeLaTeX, latexmk, ImageMagick with librsvg (SVG figures) and the Noto Sans Math
font; on Debian/Ubuntu: `texlive-xetex texlive-latex-extra texlive-fonts-recommended latexmk
tex-gyre fonts-freefont-otf fonts-noto-core xindy imagemagick librsvg2-bin`.

## Offline use

The built `_build/html` makes no network requests: MathJax 3.2.2 is bundled in
`source/_static/mathjax` (`mathjax_path` in conf.py), so the folder can be copied anywhere and
opened from disk. `node tools/offline_check.js _build/html` (Playwright) opens every page with
all non-`file://` requests blocked and checks that every formula renders.

## How faithful it is

At commit `185d7de` (before any edits to content or configuration), with the pinned toolchain
in `requirements.txt` (Sphinx 4.2.0, docutils 0.17.1, sphinx_rtd_theme 1.0.0, Pygments 2.11.2),
`make html` reproduced upstream's `html/` (commit `e660f42`) **byte for byte**:
every page, `_static/`, `_images/`, `objects.inv` and `searchindex.js`. Only `.buildinfo`
differs; it is a hash of the exact conf.py values. `make check` (`tools/check_all.py`)
rebuilds the book and diffs each section against the committed `../html`, so it now checks that
`../html` is up to date with the source.

What the HTML could not tell, and so is a best guess:

- **LaTeX-only content.** `.. only:: latex` blocks, `.. raw:: latex` and comments leave no trace
  in HTML. Two are inferred from unused images in `_static` and an inventory entry: the truth-table
  screenshots `tt-*.png` (LaTeX stand-ins for the `.. raw:: html` tables in §5.1) and
  `pascal2.png`, the static Pascal's triangle that carries the `pascal_pic` label in §6.5.
  Image widths there are guesses. The PDF can still differ from whatever the author produced.
- **Source style.** Heading underlines below `-` (`~` for subsections), directive indentation
  and list markers are conventional choices; any choice that renders identically was acceptable.
- **conf.py** values that leave no trace in HTML (LaTeX settings) are assumptions.

## Notes

- Lean code uses Pygments' Lean 3 lexer (`highlight_language = "lean"`), exactly as published;
  newer Pygments still maps `lean` to it. The colours are a custom style,
  `source/_pygments/lean_book_style.py`, reconstructed from the published `pygments.css`.
- `html_output_encoding = "ascii"` is why every non-ASCII character appears as `&#NNNN;` in the
  published HTML; drop it when moving to a newer toolchain.
- `tools/html2rst.py` is the one-off converter that produced the `.inc` files (label names come
  from `objects.inv`). The `.inc` files are now the source of truth; don't rerun it over them.
