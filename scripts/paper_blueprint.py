"""Render the blueprint in the order of the numbered results of ABPTV."""

from html import escape
import os
from pathlib import Path
import re

import markdown

if __package__:
    from .mdblueprint_support import install_lean_index_compatibility
    from .paper_status import (RESULT, SECTION, STATUS_HELP, admission_links, admissions_list,
                              proved_parts, read_admissions, read_paper_results, status_badge)
else:
    from mdblueprint_support import install_lean_index_compatibility
    from paper_status import (RESULT, SECTION, STATUS_HELP, admission_links, admissions_list,
                             proved_parts, read_admissions, read_paper_results, status_badge)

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
    coverage = {item["number"]: item for item in read_paper_results(knowledge_root, nodes)}
    admissions = read_admissions(knowledge_root)
    declarations = {ref["qualified_name"]: ref for entry in nodes.values()
                    for ref in entry["lean_refs"] if ref.get("status") == "resolved"}
    source_index = None

    def result_href(number: str) -> str:
        return f"{results[number][0].name}#result-{number.replace('.', '-')}"

    def resolve(match):
        nonlocal source_index
        kind, key, label = match.groups()
        if kind == "result":
            return f"[{label or results[key][1]}]({result_href(key)})"
        if kind == "node":
            entry = nodes[key if "." in key else f"unitary_shimura.{key}"]
            href = os.path.relpath(site / entry["href"], overview.parent).replace("\\", "/")
            return f"[{label or entry['title']}]({href})"
        if key not in declarations:
            # A paper proof may cite an auxiliary lemma that is not one of a
            # supporting entry's principal declarations. Resolve the actual
            # source without assigning it a new mathematical status.
            if source_index is None:
                install_lean_index_compatibility()
                from tools.knowledge.lean_index import index_lean_project
                source_index = index_lean_project(lean_root / "LanglandsLean")
            declaration = source_index.declarations.get(key)
            if declaration is None:
                raise ValueError(f"Unknown Lean declaration in paper: {key}")
            declarations[key] = {
                "module": "LanglandsLean." + declaration.module if declaration.module else None,
                "source_url": f"#L{declaration.line}",
                "has_sorry": declaration.has_sorry,
            }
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
        for match in matches:
            item = coverage[match[2]]
            identifier = f'result-{match[2].replace(".", "-")}'
            links = []
            for entry in item["nodes"]:
                href = os.path.relpath(site / entry["href"], overview.parent).replace("\\", "/")
                links.append(f'<a href="{escape(href, quote=True)}">{escape(entry["title"])}</a>')
            evidence = ' Verification records: ' + '; '.join(links) + '.' if links else ''
            html = re.sub(
                rf'(<h([23]) id="{identifier}">.*?)(</h\2>)',
                lambda heading: heading[1] + ' ' + status_badge(item) + heading[3] +
                f'<p class="paper-coverage" data-paper-result="{item["number"]}" '
                f'data-paper-status="{item["status"]}"><strong>Lean coverage.</strong> '
                f'{escape(item["note"])}{evidence}</p>' +
                admission_links(item, admissions, lambda identity: "index.html#admission-" + identity) +
                proved_parts(item, admissions, lambda identity: "index.html#admission-" + identity),
                html, count=1,
            )
        navigation = ['<nav aria-label="Paper section"><a href="index.html">ABPTV blueprint</a>']
        navigation.append('<ul>' + ''.join(f'<li><a href="{result_href(match[2])}">'
                          f'{escape(match[1])}</a> {status_badge(coverage[match[2]])}</li>'
                          for match in matches) + '</ul></nav>')
        pages[page] = (title, '\n'.join(navigation) + '\n' + html +
                       '<details><summary>Reading the statuses</summary>' + STATUS_HELP + '</details>')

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
        admissions_list(admissions, list(coverage.values()), result_href),
    ]
    for page, (title, _, matches) in section_pages.items():
        content.append(f'<section><h2><a href="{page.name}">{escape(title)}</a></h2>'
                       '<ul class="paper-result-list">')
        for match in matches:
            label = render(match[3]).removeprefix('<p>').removesuffix('</p>')
            item = coverage[match[2]]
            content.append(f'<li data-paper-result="{item["number"]}" '
                           f'data-paper-status="{item["status"]}"><a href="{result_href(match[2])}">'
                           f'{escape(match[1])}</a> {label} {status_badge(item)}</li>')
        content.append('</ul></section>')
    content.append(
        '<details><summary>Sources and status conventions</summary>' + STATUS_HELP +
        '<p class="paper-status-help">Shared foundations: the inherited '
        '<a href="https://github.com/Langlandsproject/Langlands">Langlands project</a> '
        'and Jia-Jun Ma’s <a href="https://github.com/jiajunma/realcoveringgroup">'
        'covering-group library</a>. ABPTV directly uses the latter’s algebraic double covers, '
        'genuine representations, and matrix groups. '
        '<a href="https://github.com/kdwong/ABPTV/blob/main/docs/knowledge/reviews/'
        'abptv-realcoveringgroup-reuse.md">Read the precise relationship</a>.</p></details>'
    )
    return "\n".join(content), pages
