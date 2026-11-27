"""Compare rebuilt HTML against the published HTML, per page or per included section.

usage: compare.py ORIG_DIR NEW_DIR PAGE [SECTION_INDEX]   (SECTION_INDEX is 1-based h2 index;
       0 = chapter preamble before the first h2; omit for the whole page)
Prints a unified diff of a normalized token stream; exit 0 iff identical.
Auto-generated ids (idN) are dropped; internal links are resolved to label names via objects.inv.
"""
import difflib, re, sys, zlib, html
from pathlib import Path
from bs4 import BeautifulSoup, NavigableString, Comment

def inventory(d):
    raw = (Path(d) / "objects.inv").read_bytes().split(b"\n", 4)[4]
    m = {}
    for line in zlib.decompress(raw).decode().splitlines():
        name, typ, _, uri = line.split(" ", 4)[:4]
        if typ == "std:label":
            m[uri.replace("$", name)] = name
    return m

def body(d, page):
    soup = BeautifulSoup((Path(d) / page).read_text(), "lxml")
    return soup.find(attrs={"itemprop": "articleBody"})

def pick(art, idx):
    top = art.find("section")
    if idx is None:
        return [art]
    h2s = [s for s in top.find_all("section", recursive=False)]
    if idx == 0:
        return [c for c in top.children if not (getattr(c, "name", None) == "section")]
    return [h2s[idx - 1]] if idx - 1 < len(h2s) else []

def norm_href(h, page, inv):
    if h.startswith("#"):
        h = page + h
    if h in inv:
        return "label:" + inv[h]
    return re.sub(r"#id\d+$", "#idN", h)

def tokens(nodes, page, inv):
    out = []
    def walk(n, inpre=False):
        if isinstance(n, Comment):
            return
        if isinstance(n, NavigableString):
            t = str(n)
            if inpre:
                out.extend("  |" + l for l in t.split("\n"))
            else:
                t = " ".join(t.split())
                if t:
                    out.append("  " + t)
            return
        if n.name == "a" and "headerlink" in (n.get("class") or []):
            return
        attrs = []
        cls = n.get("class")
        if cls and not (inpre and n.name == "span"):
            attrs.append(".".join(cls))
        if n.get("href"):
            attrs.append("href=" + norm_href(n["href"], page, inv))
        if n.get("src"):
            attrs.append("src=" + n["src"])
        for a in ("alt", "width", "style", "colspan", "rowspan"):
            if n.get(a):
                attrs.append(f"{a}={n[a]}")
        if inpre and n.name == "span":
            for c in n.children:
                walk(c, True)
            return
        out.append(f"<{n.name} {' '.join(attrs)}>".replace(" >", ">"))
        for c in n.children:
            walk(c, inpre or n.name == "pre")
        out.append(f"</{n.name}>")
    for n in nodes:
        walk(n)
    # merge consecutive pre text fragments into lines
    merged = []
    for t in out:
        if t.startswith("  |") and merged and merged[-1].startswith("  |") and not merged[-1].endswith("\x00"):
            merged[-1] += t[3:] if False else ""
        merged.append(t)
    return out

def pre_text(nodes):
    return None

def main():
    orig, new, page = sys.argv[1:4]
    idx = int(sys.argv[4]) if len(sys.argv) > 4 else None
    a = tokens(pick(body(orig, page), idx), page, inventory(orig))
    b = tokens(pick(body(new, page), idx), page, inventory(new))
    d = list(difflib.unified_diff(a, b, "published", "rebuilt", n=3, lineterm=""))
    print("\n".join(d[:400]))
    if len(d) > 400:
        print(f"... ({len(d)} diff lines total)")
    sys.exit(1 if d else 0)

if __name__ == "__main__":
    main()
