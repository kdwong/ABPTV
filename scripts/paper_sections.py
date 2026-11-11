"""Render ABPTV section catalogues using the existing theorem pages."""

from collections import Counter
from datetime import date
from html import escape
import json
import os
from pathlib import Path
import re

if __package__:
    from .paper_blueprint import numbered_blueprint
    from .paper_status import STATUS_CSS
else:
    from paper_blueprint import numbered_blueprint
    from paper_status import STATUS_CSS

TOPIC = "RepresentationTheory.RealCoveringGroups"
KNOWLEDGE = Path(__file__).resolve().parents[1] / "docs" / "knowledge"
CATALOGUES = KNOWLEDGE / "nodes" / TOPIC
WEB_TOPIC = Path("RepresentationTheory/RealCoveringGroups")
LINK = re.compile(r"\[([^\]]+)\]\(([^)]+)\)")
SECTION_FOUR_ALIASES = {
    "01_normalization": "01_root_rotations_02_normalization",
    "02_integration": "01_root_rotations_03_integration",
    "03_coverings_and_periods": "01_root_rotations_04_coverings_and_periods",
    "04_coroots": "01_root_rotations_06_coroot_endpoints",
    "05_compact_subgroups": "01_root_rotations_05_compact_rotations",
    "06_compact_types": "02_compact_types",
}


def prepare_paper_sections(site: Path, *, knowledge_root: Path = KNOWLEDGE) -> None:
    """Use source folders for reading order, retaining canonical theorem URLs."""
    catalogue_root = knowledge_root / "nodes" / TOPIC
    if not (catalogue_root / "00_prerequisites" / "topics.md").exists():
        return
    overview = site / WEB_TOPIC / "index.html"
    template = overview.read_text(encoding="utf-8")
    if len(re.findall(r"<main>.*?</main>", template, flags=re.S)) != 1:
        raise ValueError("The topic page must have exactly one main element.")
    if 'id="paper-catalogue-style"' not in template:
        style = """<style id="paper-catalogue-style">
        .paper-catalogue p { margin: .75rem 0; line-height: 1.5; }
        .paper-catalogue ul { margin: .75rem 0; padding-left: 1.4rem; }
        .paper-catalogue li { margin: .35rem 0; line-height: 1.4; }
        .paper-sections { border-collapse: collapse; width: 100%; margin: 1.25rem 0; }
        .paper-sections th, .paper-sections td { padding: .55rem .75rem; text-align: left; }
        .paper-sections th { border-bottom: 2px solid #b7bdc4; }
        .paper-sections td { border-bottom: 1px solid #dde1e5; vertical-align: top; }
        .paper-sections th:not(:first-child), .paper-sections td:not(:first-child) {
            text-align: center;
        }
        .paper-proof { border-collapse: collapse; width: 100%; margin: 1.25rem 0; }
        .paper-proof th, .paper-proof td {
            padding: .65rem .75rem; text-align: left; vertical-align: top; line-height: 1.45;
            border-bottom: 1px solid #dde1e5;
        }
        .paper-proof th { border-bottom: 2px solid #b7bdc4; }
        .paper-proof th:first-child { width: 24%; }
        .paper-catalogue h1 { overflow-wrap: anywhere; }
        .paper-catalogue h2 { margin-top: 2rem; scroll-margin-top: 1rem; }
        .paper-catalogue h3 { margin-top: 1.15rem; }
        .paper-catalogue nav ul { display: flex; flex-wrap: wrap; gap: .35rem 1rem; list-style: none; padding: 0; }
        .paper-catalogue nav li { margin: 0; }
        .paper-catalogue code { overflow-wrap: anywhere; }
        .paper-catalogue .lean-source { overflow: auto; padding: 1rem; }
        .lean-source span:target { background: #f1e5aa; }
        </style>"""
        template = template.replace("</head>", style + "\n</head>")
    if 'id="paper-status-style"' not in template:
        template = template.replace("</head>", '<style id="paper-status-style">' +
                                    STATUS_CSS + "</style>\n</head>")
    catalogues = sorted(catalogue_root.rglob("topics.md"))
    destinations = {}
    for catalogue in catalogues:
        relative = catalogue.parent.relative_to(catalogue_root)
        name = "index.html" if relative == Path(".") else (
            "paper_" + "_".join(relative.parts) + ".html"
        )
        destinations[catalogue.resolve()] = site / WEB_TOPIC / name
    entries = {}
    for base in ("nodes", "staged"):
        for source in (knowledge_root / base / TOPIC).rglob("*.md"):
            if source.name == "topics.md":
                continue
            match = re.search(r"^id:\s*(\S+)", source.read_text(encoding="utf-8"), re.M)
            if not match:
                raise ValueError(f"Missing mathematical identity: {source}")
            payload = site / "node_payloads" / (match[1].replace(".", "_") + ".json")
            entries[source.resolve()] = json.loads(payload.read_text(encoding="utf-8"))

    def href(target: str, source: Path) -> str:
        if re.match(r"(?:https?://|#)", target):
            return escape(target, quote=True)
        resolved = (source.parent / target).resolve()
        if resolved in destinations:
            destination = destinations[resolved]
        elif resolved in entries:
            destination = site / entries[resolved]["href"]
        elif resolved.name == "topics.md" and resolved.is_file():
            destination = site / resolved.parent.name.replace(".", "/") / "index.html"
        elif resolved.suffix == ".md" and resolved.is_file():
            match = re.search(r"^id:\s*(\S+)", resolved.read_text(encoding="utf-8"), re.M)
            if not match:
                raise ValueError(f"Missing mathematical identity: {resolved}")
            payload = site / "node_payloads" / (match[1].replace(".", "_") + ".json")
            destination = site / json.loads(payload.read_text(encoding="utf-8"))["href"]
        else:
            raise ValueError(f"Unresolved catalogue reference: {source}: {target}")
        relative = os.path.relpath(destination, overview.parent).replace("\\", "/")
        return escape(relative, quote=True)

    def inline(text: str, source: Path) -> str:
        parts, position = [], 0
        for match in LINK.finditer(text):
            parts.append(escape(text[position:match.start()]))
            parts.append(f'<a href="{href(match[2], source)}">{escape(match[1])}</a>')
            position = match.end()
        parts.append(escape(text[position:]))
        return "".join(parts)

    def render_guide(source: Path) -> str:
        # Catalogues use headings, paragraphs, lists, and proof tables. The original publisher
        # continues to render the mathematical statements and proofs.
        output, paragraph, in_list = [], [], False
        def flush():
            if paragraph:
                output.append("<p>" + inline(" ".join(paragraph), source) + "</p>")
                paragraph.clear()
        lines = source.read_text(encoding="utf-8").splitlines()
        index = 0
        while index < len(lines):
            line = lines[index]
            index += 1
            if not line.startswith("- ") and in_list:
                output.append("</ul>")
                in_list = False
            if (line.startswith("|") and index < len(lines)
                    and re.fullmatch(r"\s*\|(?:\s*:?-+:?\s*\|)+\s*", lines[index])):
                flush()
                headings = [cell.strip() for cell in line.strip().strip("|").split("|")]
                index += 1
                output.append('<table class="paper-proof"><thead><tr>' +
                              "".join('<th scope="col">' + inline(cell, source) + "</th>"
                                      for cell in headings) + "</tr></thead><tbody>")
                while index < len(lines) and lines[index].startswith("|"):
                    cells = [cell.strip() for cell in lines[index].strip().strip("|").split("|")]
                    if len(cells) != len(headings):
                        raise ValueError(f"Inconsistent proof table: {source}")
                    output.append("<tr>" + "".join("<td>" + inline(cell, source) + "</td>"
                                                  for cell in cells) + "</tr>")
                    index += 1
                output.append("</tbody></table>")
            elif not line.strip():
                flush()
            elif line.startswith("#"):
                flush()
                level = len(line) - len(line.lstrip("#"))
                output.append(f"<h{level}>{inline(line[level:].strip(), source)}</h{level}>")
            elif line.startswith("- "):
                flush()
                if not in_list:
                    output.append('<ul class="paper-results">')
                    in_list = True
                output.append("<li>" + inline(line[2:], source) + "</li>")
            else:
                paragraph.append(line)
        flush()
        if in_list:
            output.append("</ul>")
        return "\n".join(output)

    counts = Counter(entry["status"] for entry in entries.values())
    body = [
        "<h1>ABPTV: results by paper section</h1>",
        '<section id="abptv-graph-link" aria-label="ABPTV dependency graph">',
        f'<p><a href="../../dep_graph_document.html?topic={TOPIC}">Open the dependency graph</a></p>',
        "</section>",
        '<div class="topic-meta"><p>'
        f'{counts["proved"]} proved results; {counts["formalized"]} formalized definitions; '
        f'{counts["staged"]} proposed entries.</p></div>',
        f'<p>Catalogue updated {date.today().isoformat()}.</p>',
        "<p>General prerequisites precede the paper sections. Every proved statement retains "
        "its stated hypotheses.</p>",
        '<table class="paper-sections"><thead><tr><th scope="col">Part</th><th scope="col">Proved</th>'
        '<th scope="col">Definitions</th><th scope="col">Proposed</th></tr></thead><tbody>',
    ]
    for catalogue in catalogues:
        if catalogue.parent.parent != catalogue_root:
            continue
        title = catalogue.read_text(encoding="utf-8").splitlines()[0].lstrip("# ")
        section = catalogue.parent.name
        section_counts = Counter(
            entry["status"] for source, entry in entries.items() if section in source.parts
        )
        relative = catalogue.relative_to(catalogue_root).as_posix()
        body.append(
            f'<tr><td><a href="{href(relative, catalogue_root / "topics.md")}">'
            f'{escape(title)}</a></td><td>{section_counts["proved"]}</td>'
            f'<td>{section_counts["formalized"]}</td><td>{section_counts["staged"]}</td></tr>'
        )
    body += [
        "</tbody></table>",
        "<p>Sections 9 and 11 refer to the shared petite-constituent assertion in Section 12; "
        "their zero counts do not indicate completed proofs.</p>",
        "<p>A formalized definition does not establish existence. Proposed entries include "
        "outstanding proofs and constructions and the explicitly conjectural correspondence. "
        "The admitted root-rotation proof overview is recorded separately.</p>",
    ]
    numbered = numbered_blueprint(knowledge_root, overview, entries,
                                  f"../../dep_graph_document.html?topic={TOPIC}")

    def wrap(title, content):
        page = re.sub(r"<main>.*?</main>", lambda _: '<main>\n<div class="paper-catalogue">\n' +
                      content + "\n</div>\n</main>", template, flags=re.S)
        return re.sub(r"<title>.*?</title>", lambda _: "<title>" + escape(title) +
                      " — ABPTV</title>", page)

    pages = {}
    for catalogue, destination in destinations.items():
        content = "\n".join(body) if catalogue == (catalogue_root / "topics.md").resolve() else (
            render_guide(catalogue)
        )
        title = catalogue.read_text(encoding="utf-8").splitlines()[0].lstrip("# ")
        if numbered and destination == overview:
            pages[overview.with_name("supporting_results.html")] = wrap(
                "Supporting results", '<p><a href="index.html">ABPTV blueprint</a></p>\n' + content)
            pages[overview] = wrap("Unitary Shimura correspondences", numbered[0])
        else:
            pages[destination] = wrap(title, content)
    if numbered:
        pages.update({path: wrap(title, content) for path, (title, content) in numbered[1].items()})
    # Resolve every reference before writing generated pages.
    for destination, page in pages.items():
        destination.write_text(page, encoding="utf-8")
    prefix = "paper_04_pseudospherical_principal_series_"
    for old, new in SECTION_FOUR_ALIASES.items():
        target = prefix + new + ".html"
        if not (site / WEB_TOPIC / target).is_file():
            raise ValueError(f"Missing section catalogue: {target}")
        redirect = (
            '<!doctype html><html lang="en"><head><meta charset="utf-8">'
            f'<meta http-equiv="refresh" content="0;url={target}">'
            f'<link rel="canonical" href="{target}"><title>Section 4</title></head>'
            f'<body><p><a href="{target}">Read the revised Section 4 proof arrangement</a>'
            '</p></body></html>'
        )
        (site / WEB_TOPIC / (prefix + old + ".html")).write_text(redirect, encoding="utf-8")
