"""Render the blueprint in the order of the numbered results of ABPTV."""

from html import escape
import os
from pathlib import Path
import re

import markdown


SECTION = re.compile(r"\A# (\d+)\. ([^\n]+)\n")
RESULT = re.compile(
    r"^#{2,3} ((?:Definition|Lemma|Proposition|Theorem|Corollary|Conjecture) "
    r"(\d+\.\d+)) — ([^\n]+)$", re.M
)
REFERENCE = re.compile(r"\[\[(node|lean|result):([^|\]]+)(?:\|([^\]]+))?\]\]")
MATH = re.compile(r"\\\(.*?\\\)|\\\[.*?\\\]|\$\$.*?\$\$|(?<!\$)\$(?!\$)[^\n$]+\$", re.S)


def numbered_blueprint(knowledge_root: Path, overview: Path, entries: dict, graph: str):
    sources = sorted((knowledge_root / "paper").glob("[0-9][0-9].md"))
    if not sources:
        return None
    site = overview.parents[2]
    lean_root = knowledge_root.parents[1] / "lean"
    section_pages, results, indexed_sources = {}, {}, {}
    for source in sources:
        text = source.read_text(encoding="utf-8-sig")
        heading = SECTION.match(text)
        if heading is None or int(source.stem) != int(heading[1]):
            raise ValueError(f"Invalid paper section heading in {source}")
        page = overview.with_name(f"abptv_{source.stem}.html")
        matches = list(RESULT.finditer(text))
        numbers = [tuple(map(int, match[2].split("."))) for match in matches]
        if numbers != sorted(set(numbers)) or any(n[0] != int(heading[1]) for n in numbers):
            raise ValueError(f"Numbered results are out of order in {source}")
        for match in matches:
            results[match[2]] = (page, match[1], match[3])
        section_pages[page] = (heading[0].strip()[2:], text, matches)

    nodes = {entry["id"]: entry for entry in entries.values()}
    declarations = {ref["qualified_name"]: ref for entry in nodes.values()
                    for ref in entry["lean_refs"] if ref.get("status") == "resolved"}

    def result_href(number: str) -> str:
        return f"{results[number][0].name}#result-{number.replace('.', '-')}"

    def resolve(match):
        kind, key, label = match.groups()
        if kind == "result":
            return f"[{label or results[key][1]}]({result_href(key)})"
        if kind == "node":
            entry = nodes[key if "." in key else f"unitary_shimura.{key}"]
            href = os.path.relpath(site / entry["href"], overview.parent).replace("\\", "/")
            return f"[{label or entry['title']}]({href})"
        ref = declarations[key]
        if ref.get("has_sorry") or not ref.get("module"):
            raise ValueError(f"The cited Lean declaration lacks a complete proof: {key}")
        module = ref["module"]
        file = lean_root.joinpath(*module.split(".")).with_suffix(".lean")
        lines = indexed_sources.setdefault(module, file.read_text(encoding="utf-8-sig").splitlines())
        source_url = ref.get("source_url") or ""
        line = re.search(r"#L(\d+)$", source_url)
        if not line or int(line[1]) > len(lines):
            raise ValueError(f"Missing source location for {key}")
        return f"[`{label or key.rsplit('.', 1)[-1]}`](lean_{module}.html#L{line[1]})"

    md = markdown.Markdown(extensions=["attr_list", "tables"])

    def render(text):
        maths = []

        def preserve(match):
            source = match[0]
            if source.startswith("$$"):
                source = r"\[" + source[2:-2] + r"\]"
            elif source.startswith("$"):
                source = r"\(" + source[1:-1] + r"\)"
            maths.append(source)
            return f"ABPTVMATH{len(maths) - 1}END"

        html = md.reset().convert(REFERENCE.sub(resolve, MATH.sub(preserve, text)))
        return re.sub(r"ABPTVMATH(\d+)END", lambda m: escape(maths[int(m[1])], quote=False), html)

    pages = {}
    for page, (title, text, matches) in section_pages.items():
        with_anchors = RESULT.sub(lambda match: match[0] +
                                  f' {{#result-{match[2].replace(".", "-")}}}', text)
        html = render(with_anchors)
        navigation = ['<nav aria-label="Paper section"><a href="index.html">ABPTV blueprint</a>']
        navigation.append('<ul>' + ''.join(f'<li><a href="{result_href(match[2])}">'
                          f'{escape(match[1])}</a></li>' for match in matches) + '</ul></nav>')
        pages[page] = (title, '\n'.join(navigation) + '\n' + html)

    for module, lines in indexed_sources.items():
        listing = "\n".join(f'<span id="L{i}"><a href="#L{i}" aria-label="Line {i}">{i:4}</a>  '
                            f'{escape(line)}</span>' for i, line in enumerate(lines, 1))
        pages[overview.with_name(f"lean_{module}.html")] = (
            module, f'<p><a href="index.html">ABPTV blueprint</a></p>'
                    f'<h1>{escape(module.rsplit(".", 1)[-1])}</h1><p><code>{escape(module)}</code></p>'
                    f'<pre class="lean-source"><code>{listing}</code></pre>'
        )

    content = [
        '<h1>Unitary Shimura correspondences</h1>',
        '<p>Proofs and Lean verification arranged by the numbered results in ABPTV.</p>',
        '<p><a href="https://doi.org/10.1090/S0894-0347-06-00530-3">Read the paper</a> · '
        '<a href="supporting_results.html">Supporting results and proof statuses</a> · '
        f'<a id="abptv-graph-link" href="{escape(graph, quote=True)}">Dependency graph</a></p>',
    ]
    for page, (title, _, matches) in section_pages.items():
        content.append(f'<section><h2><a href="{page.name}">{escape(title)}</a></h2><ul>')
        for match in matches:
            label = render(match[3]).removeprefix('<p>').removesuffix('</p>')
            content.append(f'<li><a href="{result_href(match[2])}">{escape(match[1])}</a> {label}</li>')
        content.append('</ul></section>')
    return "\n".join(content), pages
