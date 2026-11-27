# Sphinx configuration for "The Mechanics of Proof".
# Reconstructed from the published HTML: with the versions in ../requirements.txt it
# reproduces that HTML byte for byte.

import os
import sys

sys.path.insert(0, os.path.abspath("_pygments"))

project = "The Mechanics of Proof"
author = "Heather Macbeth"
copyright = "2022-2024, Heather Macbeth.  All rights reserved"

# imgconverter turns the SVG figures into PNG for the LaTeX build; HTML is unaffected.
extensions = ["sphinx.ext.mathjax", "sphinx.ext.imgconverter"]

master_doc = "index"
source_suffix = ".rst"
exclude_patterns = ["_build", "**/*.inc"]

# Lean code is highlighted with Pygments' Lean 3 lexer (alias "lean"), which is what the
# published HTML was produced with; Pygments >= 2.18 still maps "lean" to it.
highlight_language = "lean"

numfig = True
numfig_secnum_depth = 1

pygments_style = "lean_book_style.LeanBookStyle"

html_theme = "sphinx_rtd_theme"
html_title = "The Mechanics of Proof, by Heather Macbeth"
html_static_path = ["_static"]
html_css_files = ["css/custom.css"]
html_favicon = "_static/favicon.ico"

latex_engine = "xelatex"
latex_documents = [
    ("latexindex", "mechanics_of_proof.tex", "The Mechanics of Proof", "Heather Macbeth", "manual"),
]
# The published HTML has every non-ASCII character as a numeric entity.
html_output_encoding = "ascii"

# \frontmatter, \mainmatter and \appendix (raw LaTeX in the sources) need the book class.
latex_docclass = {"manual": "book"}
latex_elements = {
    # Glyphs the default LaTeX fonts lack: ⦍ ⦐ (custom notation in some Lean code blocks)
    # and ℚ written directly inside math.
    "preamble": r"""
\usepackage{newunicodechar}
\newfontfamily\mathsymbolfont{Noto Sans Math}
\newunicodechar{⦍}{{\mathsymbolfont ⦍}}
\newunicodechar{⦐}{{\mathsymbolfont ⦐}}
\newunicodechar{ℚ}{\ifmmode\mathbb{Q}\else{\mathsymbolfont ℚ}\fi}
""",
}

# Serve MathJax from _static so the HTML works offline (no CDN request).
mathjax_path = "mathjax/tex-mml-chtml.js"
