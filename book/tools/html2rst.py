"""Reconstruct the reST `.inc` section files of the book from the published Sphinx HTML.

usage: html2rst.py HTML_DIR SOURCE_DIR [DOCNAME ...]

For each chapter page DOCNAME.html, the h2 sections are matched in order to the
`.. include::` lines of SOURCE_DIR/DOCNAME.rst and each is written to its .inc file.
Code blocks and math are copied mechanically from the HTML; label names come from
objects.inv.  Constructs the converter cannot reverse are emitted with a `.. TODO` comment.
"""
import html as htmllib
import re
import sys
import zlib
from pathlib import Path

from bs4 import BeautifulSoup, Comment, NavigableString, Tag

HTML_DIR = SOURCE_DIR = None
RAW = ""  # raw text of the current page, for verbatim `.. raw:: html` blocks
LABELS = {}  # "page.html#anchor" -> label name
PAGE = ""

HEADING_CHARS = {1: "=", 2: "-", 3: "~", 4: "^"}
INDENT = "   "

START_OK = set(" \t\n-:/'\"<([{") | set("‘“«")
END_OK = set(" \t\n-.,:;!?\\/'\")]}>") | set("’”»")


def load_labels():
    raw = (HTML_DIR / "objects.inv").read_bytes().split(b"\n", 4)[4]
    for line in zlib.decompress(raw).decode().splitlines():
        name, typ, _, uri = line.split(" ", 4)[:4]
        if typ == "std:label":
            LABELS[uri.replace("$", name)] = name


def label_for(anchor):
    return LABELS.get(f"{PAGE}#{anchor}")


def classes(n):
    return n.get("class") or [] if isinstance(n, Tag) else []


# ---------------------------------------------------------------- inline


def unsmart(t):
    return (t.replace("\u2019", "'").replace("\u2018", "'").replace("\u201c", '"')
            .replace("\u201d", '"').replace("\u2014", "---").replace("\u2013", "--")
            .replace("\u2026", "..."))


def escape(t):
    t = t.replace("\\", "\\\\").replace("*", "\\*").replace("`", "\\`").replace("|", "\\|")
    t = re.sub(r"(\w)_(?=\W|$)", r"\1\\_", t)
    return t


class Inline:
    """Accumulates inline reST, inserting escaped spaces where markup would not be recognised."""

    def __init__(self):
        self.parts = []
        self.refnames = set()

    def text(self, t):
        self.parts.append(("t", t))

    def markup(self, m):
        self.parts.append(("m", m))

    def render(self):
        out = ""
        for i, (kind, s) in enumerate(self.parts):
            if kind == "m":
                if out and out[-1] not in START_OK:
                    out += "\\ "
                out += s
                nxt = self.parts[i + 1][1] if i + 1 < len(self.parts) else ""
                if nxt and nxt[0] not in END_OK:
                    out += "\\ "
            else:
                out += s
        return out


def math_inline(n):
    t = n.get_text()
    m = re.fullmatch(r"\\\((.*)\\\)", t, re.S)
    return m.group(1) if m else t


def literal_text(n):
    return n.get_text()


def inline_nodes(nodes, ctx):
    il = Inline()
    for n in nodes:
        inline_node(n, il, ctx)
    return il.render()


def inline_node(n, il, ctx):
    if isinstance(n, Comment):
        return
    if isinstance(n, NavigableString):
        il.text(escape(unsmart(str(n))))
        return
    c = classes(n)
    name = n.name
    if name == "span" and "math" in c:
        il.markup(f":math:`{math_inline(n)}`")
    elif name == "code" and "literal" in c:
        il.markup(f"``{literal_text(n)}``")
    elif name == "em":
        il.markup(f"*{inline_nodes(n.children, ctx)}*")
    elif name == "strong":
        il.markup(f"**{inline_nodes(n.children, ctx)}**")
    elif name == "cite":
        il.markup(f"`{inline_nodes(n.children, ctx)}`")
    elif name == "a" and "footnote-reference" in c:
        il.markup("[#]_")
    elif name == "a" and "external" in c:
        url = n["href"]
        txt = unsmart(n.get_text())
        if txt == url:
            il.markup(url)
        else:
            sfx = "__" if txt in ctx["refnames"] else "_"
            ctx["refnames"].add(txt)
            il.markup(f"`{txt} <{url}>`{sfx}")
    elif name == "a" and "internal" in c:
        href = n.get("href", "")
        full = href if not href.startswith("#") else PAGE + href
        lab = LABELS.get(full)
        span = n.find("span")
        sc = classes(span) if span else []
        txt = n.get_text()
        if lab and "std-numref" in sc:
            fmt = re.sub(r"\d+(\.\d+)*(?!.*\d)", "%s", txt, count=1)
            il.markup(f":numref:`{fmt} <{lab}>`" if fmt != "%s" or True else "")
        elif lab:
            il.markup(f":ref:`{txt} <{lab}>`")
        elif "std-doc" in sc or href.endswith(".html"):
            il.markup(f":doc:`{txt} <{href[:-5]}>`")
        else:
            il.markup(f"`{txt} <{href}>`_  .. TODO internal link")
    elif name == "span" and not n.get_text() and n.get("id"):
        pass  # inline target; label emitted at block level if it is one
    elif name == "br":
        il.text("\n")
    elif name in ("span", "sup", "sub"):
        il.text(inline_nodes(n.children, ctx))
    else:
        il.markup(f"`{n.get_text()}` .. TODO inline <{name} {c}>")


# ---------------------------------------------------------------- blocks


def indent(lines, pre=INDENT):
    return [pre + l if l.strip() else "" for l in lines]


def para_lines(n, ctx):
    text = inline_nodes(n.children, ctx)
    return [l.strip() for l in text.strip("\n").split("\n")]


RAW_TAGS = ("table", "br", "iframe", "center", "hr")


def is_raw(n):
    return isinstance(n, Tag) and n.name in RAW_TAGS and "docutils" not in classes(n)


def raw_span(n):
    """(start, end) offsets of element n in the page source."""
    lines = RAW.split("\n")
    start = sum(len(l) + 1 for l in lines[: n.sourceline - 1]) + n.sourcepos
    src = raw_source(n)
    return start, start + len(src)


def raw_source(n):
    """Verbatim source text of element n (html.parser keeps line/col of the start tag)."""
    lines = RAW.split("\n")
    start = sum(len(l) + 1 for l in lines[: n.sourceline - 1]) + n.sourcepos
    tag = n.name
    depth, i = 0, start
    pat = re.compile(rf"<(/?){tag}\b[^>]*?(/?)>", re.I)
    for m in pat.finditer(RAW, start):
        if m.group(1):
            depth -= 1
        elif not m.group(2):
            depth += 1
        else:
            if depth == 0:
                return RAW[start:m.end()]
        if depth == 0:
            return RAW[start:m.end()]
    return str(n)


def split_parts(body):
    """Split the align body Sphinx emits back into its equations: the separators are the
    top-level \\\\ that are outside \\begin{split}...\\end{split}."""
    parts, depth, cur, i = [], 0, "", 0
    while i < len(body):
        if body.startswith("\\begin{split}", i):
            depth += 1
        elif body.startswith("\\end{split}", i):
            depth -= 1
        if depth == 0 and body.startswith("\\\\", i):
            parts.append(cur)
            cur, i = "", i + 2
            continue
        cur += body[i]
        i += 1
    parts.append(cur)
    return parts


def math_block(n):
    t = n.get_text().strip("\n")
    m = re.fullmatch(r"\\\[(.*)\\\]", t, re.S)
    t = m.group(1) if m else t
    m = re.fullmatch(r"\\begin\{split\}(.*)\\end\{split\}", t, re.S)
    if m:
        return m.group(1).split("\n")
    m = re.fullmatch(r"\s*\\begin\{align\}\\begin\{aligned\}(.*)\\end\{aligned\}\\end\{align\}\s*", t, re.S)
    if m:
        eqs = split_parts(m.group(1))
        out = []
        for e in eqs:
            e = re.sub(r"^\\begin\{split\}(.*)\\end\{split\}$", r"\1", e, flags=re.S)
            out += e.split("\n") + [""]
        return out[:-1]
    return t.split("\n")


def admonition_title(n):
    t = n.find("p", class_="admonition-title", recursive=False)
    return t


def list_marker(kind, i):
    if kind == "arabic":
        return f"{i}."
    if kind == "loweralpha":
        return f"{chr(96 + i)}."
    if kind == "lowerroman":
        romans = ["i", "ii", "iii", "iv", "v", "vi", "vii", "viii", "ix", "x", "xi", "xii"]
        return f"{romans[i - 1]}."
    return "*"


def block_children(nodes, ctx, depth):
    out = []
    pending = []
    nodes = list(nodes)
    i = 0
    while i < len(nodes):
        n = nodes[i]
        i += 1
        if isinstance(n, Comment):
            continue
        if isinstance(n, NavigableString):
            if str(n).strip():
                out.append(["", ".. TODO stray text: " + str(n).strip()])
            continue
        if is_raw(n):
            # consecutive raw HTML elements came from one `.. raw:: html` directive
            run = [n]
            j = i
            while j < len(nodes) and (is_raw(nodes[j]) or (isinstance(nodes[j], NavigableString)
                                                          and not str(nodes[j]).strip())):
                if is_raw(nodes[j]):
                    run.append(nodes[j])
                    i = j + 1
                j += 1
            src = RAW[raw_span(run[0])[0]:raw_span(run[-1])[1]]
            # non-ASCII characters only appear as entities because of html_output_encoding
            src = re.sub(r"&#(\d+);", lambda m: chr(int(m.group(1))) if int(m.group(1)) > 127 else m.group(0), src)
            out.append([".. raw:: html", ""] + indent(src.split("\n")))
            continue
        lines = block(n, ctx, depth)
        if lines is None:
            continue
        out.append(lines)
    res = []
    for b in out:
        if res and res[-1] != "":
            res.append("")
        res.extend(b)
    return res


def labels_before(n):
    labs = []
    ids = []
    if n.get("id"):
        ids.append(n["id"])
    for ch in n.children:
        if isinstance(ch, Tag) and ch.name == "span" and ch.get("id") and not ch.get_text():
            ids.append(ch["id"])
        elif isinstance(ch, Tag):
            break
    for i in ids:
        lab = label_for(i)
        if lab and lab not in labs:
            labs.append(lab)
    return [f".. _{l}:" for l in labs]


def block(n, ctx, depth):
    lines = block_inner(n, ctx, depth)
    if lines is None or n.name in ("section", "figure", "table", "span") or not n.get("id"):
        return lines
    # an explicit target in front of a paragraph/admonition/code block: ids made from names
    # that start with a digit (e.g. 1_3_8) become idN, so such names are not recoverable
    anchor = n["id"]
    lab = label_for(anchor)
    if not lab:
        if re.fullmatch(r"id\d+", anchor):
            ctx["anon"] = ctx.get("anon", 0) + 1
            lab = f"{PAGE[:-5].lower()}_target_{ctx['anon']}"
        else:
            lab = anchor.replace("-", "_")
    return [f".. _{lab}:", ""] + lines


def block_inner(n, ctx, depth):
    c = classes(n)
    name = n.name
    if name == "section":
        h = n.find(re.compile(r"h\d"), recursive=False)
        title = inline_nodes([x for x in h.children if not (isinstance(x, Tag) and (
            "section-number" in classes(x) or "headerlink" in classes(x)))], ctx).strip()
        out = labels_before(n)
        if out:
            out.append("")
        out += [title, HEADING_CHARS[depth] * len(title)]
        body = list(h.next_siblings)  # label spans before the heading are handled above
        rest = block_children(body, ctx, depth + 1)
        if rest:
            out += [""] + rest
        return out
    if name == "span" and n.get("id") and not n.get_text():
        lab = label_for(n["id"])
        return [f".. _{lab}:"] if lab else None
    if name == "p" and "rubric" in c:
        return [f".. rubric:: {inline_nodes(n.children, ctx).strip()}"]
    if name == "p":
        return para_lines(n, ctx)
    if name == "div" and "admonition" in c:
        t = admonition_title(n)
        title = inline_nodes(t.children, ctx).strip()
        out = [f".. admonition:: {title}"]
        expected = "admonition-" + re.sub(r"[^a-z0-9]+", "-", title.lower()).strip("-")
        if expected not in c:
            out.append(f"   :class: {' '.join(x for x in c if x != 'admonition')}")
        body = block_children([x for x in n.children if x is not t], ctx, depth)
        return out + [""] + indent(body)
    if name == "div" and "math" in c:
        return [".. math::", ""] + indent(math_block(n))
    if name == "div" and any(x.startswith("highlight-") for x in c):
        lang = [x for x in c if x.startswith("highlight-")][0][len("highlight-"):]
        code = n.find("pre").get_text()
        code = code[:-1] if code.endswith("\n") else code
        return [f".. code-block:: {lang}", ""] + indent(code.split("\n"))
    if name == "div" and "highlight" in c:
        code = n.find("pre").get_text().rstrip("\n")
        return ["::", ""] + indent(code.split("\n"))
    if name in ("ul", "ol"):
        kind = next((k for k in ("arabic", "loweralpha", "lowerroman", "upperalpha") if k in c), "bullet")
        start = int(n.get("start", 1))
        out = []
        for i, li in enumerate(n.find_all("li", recursive=False), start):
            m = list_marker(kind, i)
            inner = block_children(li.children, ctx, depth) if li.find(["p", "div", "ul", "ol"], recursive=False) \
                else para_lines(li, ctx)
            pad = " " * (len(m) + 1)
            first = True
            item = []
            for l in inner:
                if first:
                    item.append(f"{m} {l}")
                    first = False
                else:
                    item.append(pad + l if l.strip() else "")
            if out and "simple" not in c:
                out.append("")
            out += item
        return out
    if name == "blockquote":
        inner = n.find("div", recursive=False) or n
        body = []
        for ch in inner.children:
            if isinstance(ch, Tag) and "attribution" in classes(ch):
                txt = inline_nodes(ch.children, ctx).strip()
                txt = re.sub(r"^---\s*", "", txt)
                body += ["", "-- " + txt]
        main = block_children([x for x in inner.children if not (isinstance(x, Tag) and "attribution" in classes(x))],
                              ctx, depth)
        return indent(main + body)
    if name == "dl" and "footnote" in c:
        out = []
        for dt in n.find_all("dt", recursive=False):
            dd = dt.find_next_sibling("dd")
            body = block_children(dd.children, ctx, depth)
            if out:
                out.append("")
            out.append(".. [#] " + body[0])
            out += indent(body[1:], "   ")
        return out
    if name == "figure" or (name in ("img", "a") and ("image-reference" in c or name == "img")):
        return image_block(n, ctx)
    if name == "table" and "docutils" in c:
        return table_block(n, ctx)
    if name in ("table", "br", "div", "iframe", "center", "hr"):
        src = raw_source(n)
        return [".. raw:: html", ""] + indent(src.split("\n"))
    return [f".. TODO unhandled block <{name} class={c}>"] + indent(str(n).split("\n"))


def image_opts(img):
    opts = []
    style = img.get("style", "")
    m = re.search(r"width:\s*([\d.]+(px|%|em))", style)
    if m:
        opts.append(f"   :width: {m.group(1)}")
    m = re.search(r"height:\s*([\d.]+(px|%|em))", style)
    if m:
        opts.append(f"   :height: {m.group(1)}")
    return opts


def image_block(n, ctx):
    out = []
    if n.name == "figure":
        labs = labels_before(n)
        if labs:
            out += labs + [""]
        img = n.find("img")
        src = img["src"].replace("_images/", "/_static/")
        out.append(f".. figure:: {src}")
        out += image_opts(img)
        al = [x for x in classes(n) if x.startswith("align-") and x != "align-default"]
        if al:
            out.append(f"   :align: {al[0][6:]}")
        cap = n.find("span", class_="caption-text")
        if cap:
            out += ["", "   " + inline_nodes(cap.children, ctx).strip().replace("\n", "\n   ")]
        return out
    img = n if n.name == "img" else n.find("img")
    src = img["src"].replace("_images/", "/_static/")
    out.append(f".. image:: {src}")
    out += image_opts(img)
    al = [x for x in classes(img) if x.startswith("align-")]
    if al:
        out.append(f"   :align: {al[0][6:]}")
    return out


def table_block(n, ctx):
    out = []
    labs = labels_before(n)
    if labs:
        out += labs + [""]
    cap = n.find("span", class_="caption-text")
    title = inline_nodes(cap.children, ctx).strip() if cap else ""
    out.append(f".. list-table:: {title}".rstrip())
    widths = [re.search(r"([\d.]+)%", col.get("style", "")) for col in n.find_all("col")]
    if widths and all(widths):
        out.append("   :widths: " + " ".join(str(round(float(w.group(1)))) for w in widths))
    thead = n.find("thead")
    head_rows = thead.find_all("tr", recursive=False) if thead else []
    if head_rows:
        out.append(f"   :header-rows: {len(head_rows)}")
    rows = n.find_all("tr")
    stubs = 0
    if rows:
        cells = rows[-1].find_all(["td", "th"], recursive=False)
        stubs = sum(1 for x in cells if "stub" in classes(x))
    if stubs:
        out.append(f"   :stub-columns: {stubs}")
    out.append("")
    for r in rows:
        for j, cell in enumerate(r.find_all(["td", "th"], recursive=False)):
            body = block_children(cell.children, ctx, 9) if cell.find(["p", "div", "ul", "ol"], recursive=False) \
                else para_lines(cell, ctx)
            body = body or [""]
            pre = "   * - " if j == 0 else "     - "
            out.append((pre + body[0]).rstrip())
            out += indent(body[1:], "       ")
    return out


# ---------------------------------------------------------------- driver


def includes_of(docname):
    rst = (SOURCE_DIR / f"{docname}.rst").read_text()
    return re.findall(r"^\.\. include:: (\S+)", rst, re.M)


def convert(docname):
    global RAW, PAGE
    PAGE = f"{docname}.html"
    RAW = (HTML_DIR / PAGE).read_text()
    soup = BeautifulSoup(RAW, "html.parser")
    art = soup.find(attrs={"itemprop": "articleBody"})
    top = art.find("section")
    h2s = top.find_all("section", recursive=False)
    incs = includes_of(docname)
    ctx = {"refnames": set()}
    if len(h2s) == len(incs):
        units = [(inc, block(s, ctx, 2)) for inc, s in zip(incs, h2s)]
    elif len(incs) == 1:
        h1 = top.find("h1")
        after = list(h1.next_siblings)
        units = [(incs[0], block_children(after, ctx, 2))]
    else:
        sys.exit(f"{docname}: {len(h2s)} h2 sections vs {len(incs)} includes")
    for inc, lines in units:
        path = SOURCE_DIR / inc
        path.parent.mkdir(parents=True, exist_ok=True)
        text = "\n".join(l.rstrip() for l in lines).strip("\n") + "\n"
        path.write_text(text)
        print(f"wrote {path.relative_to(SOURCE_DIR)} ({len(lines)} lines)")


def main():
    global HTML_DIR, SOURCE_DIR
    HTML_DIR, SOURCE_DIR = Path(sys.argv[1]), Path(sys.argv[2])
    load_labels()
    docs = sys.argv[3:] or sorted(p.stem for p in SOURCE_DIR.glob("*.rst") if includes_of(p.stem))
    for d in docs:
        convert(d)


main()
