#!/usr/bin/env python3
"""Write a self-contained progress page from the mathematical entries."""

from __future__ import annotations

import argparse
from collections import Counter
from datetime import datetime, timedelta, timezone
from hashlib import sha256
from html import escape
import json
import os
from pathlib import Path
import re
from urllib.parse import quote

import yaml

if __package__:
    from .progress_graph import GRAPH_CSS, render_dependency_graph, result_anchor
    from .paper_status import (LABELS, STATUS_CSS, admission_links, admissions_list,
                               proved_parts, read_admissions, read_paper_results, status_badge)
else:
    from progress_graph import GRAPH_CSS, render_dependency_graph, result_anchor
    from paper_status import (LABELS, STATUS_CSS, admission_links, admissions_list,
                              proved_parts, read_admissions, read_paper_results, status_badge)

REPOSITORY = Path(__file__).resolve().parents[1]
TOPIC = "RepresentationTheory.RealCoveringGroups"
HC_TOPIC = "RepresentationTheory.HarishChandra"
HONG_KONG = timezone(timedelta(hours=8), "HKT")
def section_key(folder: str) -> str:
    """Group supporting entries by paper number, independently of folder names."""
    match = re.match(r"^(\d{2})_", folder)
    return str(int(match[1])) if match else folder


def read_entries(root: Path) -> tuple[list[dict], dict[str, str], str]:
    """Read exact recorded statuses, rejecting missing or duplicate identities."""
    knowledge = root / "docs" / "knowledge"
    sections = {}
    for path in sorted((knowledge / "nodes" / TOPIC).glob("*/topics.md")):
        heading = path.read_text(encoding="utf-8-sig").splitlines()[0]
        sections[section_key(path.parent.name)] = heading.lstrip("# ").strip()
    for path in sorted((knowledge / "paper").glob("[0-9][0-9].md")):
        heading = path.read_text(encoding="utf-8-sig").splitlines()[0]
        sections[str(int(path.stem))] = heading.lstrip("# ").strip()
    sections["0"] = "General prerequisites (this catalogue only)"
    entries, identities, digest = [], set(), sha256()
    for area in ("nodes", "staged"):
        # The general results retain their paper sections under HarishChandra.
        # Its independent subject entries have no ABPTV section number.
        paths = list((knowledge / area / TOPIC).rglob("*.md"))
        paths.extend((knowledge / area / HC_TOPIC).glob("[0-9][0-9]_*/**/*.md"))
        for path in sorted(paths):
            if path.name == "topics.md":
                continue
            raw = path.read_bytes()
            text = raw.decode("utf-8-sig").replace("\r\n", "\n")
            parts = text.split("\n---\n", 1)
            if not text.startswith("---\n") or len(parts) != 2:
                raise ValueError(f"Missing YAML frontmatter: {path}")
            metadata = yaml.safe_load(parts[0][4:])
            for field in ("id", "title", "status"):
                if not isinstance(metadata.get(field), str) or not metadata[field].strip():
                    raise ValueError(f"Missing {field}: {path}")
            if metadata["id"] in identities:
                raise ValueError(f"Duplicate mathematical identity: {metadata['id']}")
            identities.add(metadata["id"])
            _, *folders, _ = path.relative_to(knowledge / area).parts
            folder_name = folders[0] if folders else "other"
            section = section_key(folder_name)
            sections.setdefault(section, "Other entries" if section == "other" else
                                folder_name.replace("_", " "))
            source = path.relative_to(root).as_posix()
            digest.update(source.encode("utf-8") + b"\0" + raw + b"\0")
            entries.append({"id": metadata["id"], "title": metadata["title"],
                            "status": metadata["status"], "section": section,
                            "kind": metadata.get("kind"),
                            "source": source,
                            "declarations": (metadata.get("lean") or {}).get("declarations", [])})
    for path in sorted((knowledge / "paper").glob("*")):
        if path.suffix in {".md", ".json"}:
            digest.update(path.relative_to(root).as_posix().encode("utf-8") + b"\0" +
                          path.read_bytes() + b"\0")
    entries.sort(key=lambda item: (item["section"], item["title"].casefold(), item["id"]))
    return entries, dict(sorted(sections.items(), key=lambda pair:
                                (0, int(pair[0])) if pair[0].isdigit() else (1, pair[0]))), digest.hexdigest()


def milestone_rows(record: dict, paper: list[dict]) -> list[dict]:
    """Read shared milestones; mathematical completion follows the numbered results."""
    by_number = {item["number"]: item for item in paper}
    rows = []
    for milestone in record.get("milestones", []):
        numbers = set(milestone.get("results", []))
        for section in milestone.get("sections", []):
            selected = {item["number"] for item in paper if item["section"] == section}
            if not selected:
                raise ValueError(f"Unknown milestone section: {section}")
            numbers.update(selected)
        missing = numbers - by_number.keys()
        if missing:
            raise ValueError(f"Unknown milestone results: {sorted(missing)}")
        completed_statuses = {"proved", "proved-with-admissions", "formalized"}
        if milestone.get("accepts_admitted_results", False):
            completed_statuses.add("paper-input")
        complete = (all(by_number[number]["status"] in completed_statuses
                        for number in numbers) if numbers else milestone.get("complete", False))
        rows.append({**milestone, "complete": complete})
    return rows


def update_readme(root: Path, record: dict, paper: list[dict] | None = None) -> None:
    """Keep the README checklist consistent with the offline report."""
    path = root / "README.md"
    if not path.exists():
        return
    text = path.read_text(encoding="utf-8-sig")
    start, end = "<!-- BEGIN ABPTV MILESTONES -->", "<!-- END ABPTV MILESTONES -->"
    if start not in text and end not in text:
        return
    if text.count(start) != 1 or text.count(end) != 1 or text.index(start) > text.index(end):
        raise ValueError("Invalid README milestone markers")
    if paper is None:
        entries, _, _ = read_entries(root)
        paper = read_paper_results(root / "docs" / "knowledge", {item["id"]: item for item in entries})
    checklist = "\n".join(f'- [{"x" if item["complete"] else " "}] **{item["id"]}** '
                          f'{item["title"]}' for item in milestone_rows(record, paper))
    updated = text.split(start)[0] + start + "\n\n" + checklist + "\n\n" + end + text.split(end)[1]
    if updated != text:
        path.write_text(updated, encoding="utf-8", newline="\n")


def render_page(root: Path, output: Path, record: dict, *, updated: str,
                report: tuple | None = None) -> str:
    if report is None:
        entries, sections, digest = read_entries(root)
        paper = read_paper_results(root / "docs" / "knowledge",
                                  {entry["id"]: entry for entry in entries})
    else:
        entries, sections, digest, paper = report
    by_number = {item["number"]: item for item in paper}
    admissions = read_admissions(root / "docs" / "knowledge")
    dependency_record = root / "docs" / "knowledge" / "paper" / "lean-dependencies.json"
    dependency_audit = (json.loads(dependency_record.read_text(encoding="utf-8"))
                        if dependency_record.exists() else None)

    source_base_url = record.get("source_base_url")

    def source_link(source: str | Path) -> str:
        if source_base_url:
            path = (root / source).relative_to(root).as_posix()
            return escape(f"{source_base_url.rstrip('/')}/{quote(path, safe='/._-')}", quote=True)
        target = os.path.relpath(root / source, output.parent).replace("\\", "/")
        return quote(target, safe="/._-")

    def dependency_link(dependency) -> str:
        number = dependency if isinstance(dependency, str) else dependency["number"]
        target = by_number[number]
        part = "" if isinstance(dependency, str) else dependency.get("part", "")
        label = target["name"] + (f" ({part})" if part else "")
        state = {"partial": "partial", "not-formalized": "not formalized",
                 "paper-input": "unproved input", "conjecture": "conjecture"}.get(target["status"])
        if state:
            label += f" — {'full result ' if part else ''}{state}"
        return (f'<a class="dependency dependency-{target["status"]}" href="#{result_anchor(number)}" '
                f'title="{escape(LABELS[target["status"]], quote=True)}">{escape(label)}</a>')

    paper_sections = []
    for section in dict.fromkeys(item["section"] for item in paper):
        selected = [item for item in paper if item["section"] == section]
        rows = []
        for item in selected:
            dependencies = " · ".join(dependency_link(dep) for dep in item["dependencies"])
            if not dependencies:
                dependencies = ("Supporting theory; see formal sources." if item["dependencies_reviewed"]
                                else "Dependency assessment pending.")
            sources = ''.join(f'<li><a href="{source_link(node["source"])}">'
                              f'{escape(node["title"])}</a> <span class="source-status">'
                              f'({escape(node["status"])})</span></li>' for node in item["nodes"])
            extra = (f'<p>{escape(item["dependency_note"])}</p>' if item["dependency_note"] else '')
            rows.append(
                f'<li id="{result_anchor(item["number"])}" data-paper-result="{item["number"]}" '
                f'data-paper-status="{item["status"]}">'
                f'<div class="result-heading"><a class="result-name" href="{source_link(item["source"])}">'
                f'{escape(item["name"])}</a>{status_badge(item)}</div>'
                f'<div class="result-title">{escape(item["title"])}</div>'
                f'<p class="dependencies"><strong>Paper prerequisites</strong> {dependencies}</p>'
                f'{admission_links(item, admissions, lambda identity: "#admission-" + identity)}'
                f'{proved_parts(item, admissions, lambda identity: "#admission-" + identity)}'
                '<details class="result-notes"><summary>Scope and formal sources</summary>'
                f'<p>{escape(item["note"])}</p>{extra}'
                f'<ul class="source-list">{sources}</ul></details></li>')
        paper_sections.append(
            f'<details class="paper-section" id="paper-section-{section}">'
            f'<summary>{escape(selected[0]["section_title"])}</summary>'
            f'<ul class="paper-entries">{"".join(rows)}</ul></details>')

    milestones = milestone_rows(record, paper)
    checklist = ''.join(
        f'<li data-milestone="{escape(item["id"], quote=True)}" '
        f'data-complete="{str(item["complete"]).lower()}">'
        f'<span aria-label="{"Complete" if item["complete"] else "Incomplete"}">'
        f'{"✓" if item["complete"] else "□"}</span> '
        f'<span><strong>{escape(item["id"])}</strong> {escape(item["title"])}</span></li>'
        for item in milestones)
    milestone_section = (
        '<details id="milestones"><summary>Project milestones</summary>'
        f'<ul class="milestones">{checklist}</ul></details>' if milestones else '')
    verification_record = record.get("verification_record")
    verification_link = (
        f'<p><a href="{source_link(verification_record)}">Verification record</a></p>'
        if verification_record else '')
    title = escape(record.get("title", "ABPTV progress"))
    return f'''<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="description" content="ABPTV paper statements, formalization status, and mathematical prerequisites.">
<meta name="source-digest" content="{digest}">
<title>{title}</title>
<style>
{STATUS_CSS}
:root {{color-scheme:light; --ink:#252c32; --muted:#626d75; --paper:#fbfaf7; --line:#dddcd5; --accent:#28564f}}
* {{box-sizing:border-box}}
body {{margin:0; background:var(--paper); color:var(--ink); font:16px/1.55 Georgia,"Times New Roman",serif}}
main {{max-width:1080px; margin:auto; padding:32px 28px 48px}}
a {{color:var(--accent); text-underline-offset:3px; overflow-wrap:anywhere}}
h1 {{font-weight:normal; font-size:2.6rem; line-height:1.1; margin:0 0 10px}}
h2 {{font-weight:normal; font-size:1.6rem; margin:22px 0 10px}}
header {{padding-bottom:16px; border-bottom:2px solid var(--ink); margin-bottom:8px}}
.goal {{margin:0 0 6px}}
.updated,.dependencies,.source-status,.result-notes,.verification {{font: .85rem/1.6 Arial,Helvetica,sans-serif}}
.updated,.source-status {{color:var(--muted)}}
summary {{cursor:pointer; padding:11px 0}}
.paper-section {{border-bottom:1px solid var(--line); scroll-margin-top:18px}}
.paper-section > summary {{font-size:1.05rem; font-weight:600}}
.paper-entries,.milestones {{list-style:none; padding:0; margin:0}}
.paper-entries > li {{padding:15px 16px; border-top:1px solid var(--line); scroll-margin-top:20px}}
.paper-entries > li:target {{background:#f4efdb; border-left:3px solid #a78b3c}}
.result-heading {{display:flex; align-items:baseline; flex-wrap:wrap; gap:6px 14px}}
.result-name {{font-weight:bold}}
.paper-badge {{margin-left:0}}
.result-title {{margin-top:3px}}
.dependencies {{margin:7px 0 0}}
.dependency-partial,.dependency-not-formalized,.dependency-paper-input {{color:#805914}}
.dependency-conjecture {{color:#694386}}
.result-notes {{color:#495764}}
.result-notes > summary {{padding:4px 0; color:var(--muted); font-size:.79rem}}
.result-notes p {{margin:7px 0}}
.admissions {{padding-left:23px; font-size:.92rem}}
.admissions li {{margin:10px 0; scroll-margin-top:18px}}
.admission-uses {{display:block; font:.82rem/1.6 Arial,Helvetica,sans-serif; color:var(--muted)}}
.proved-part {{margin-top:10px; padding-left:12px; border-left:2px solid #a8cbb6; font:.85rem/1.6 Arial,Helvetica,sans-serif}}
.proved-part p {{margin:5px 0}}
.source-list {{padding-left:19px; margin:8px 0}}
.source-list li {{margin:3px 0}}
.milestones li {{display:flex; gap:9px; padding:5px 0; font-size:.92rem}}
[data-complete="true"] > span:first-child {{color:var(--accent)}}
#verification {{margin-top:22px; border-top:1px solid var(--line)}}
.verification p {{margin:8px 0}}
{GRAPH_CSS}
@media(max-width:600px) {{main {{padding:24px 17px 36px}} h1 {{font-size:2.2rem}} .paper-entries > li {{padding:13px 5px}}}}
@media print {{body {{background:white}} main {{max-width:none; padding:0}} .paper-entries > li {{break-inside:avoid}}}}
</style>
</head>
<body><main>
<header><h1>{title}</h1>
<p class="goal">{escape(record.get("project_goal", "Formalize the whole ABPTV paper, including its required foundations."))}</p>
<div class="updated">Updated <time datetime="{escape(updated, quote=True)}">{escape(updated)}</time></div>
</header>
{milestone_section}
{admissions_list(admissions, paper, lambda number: "#" + result_anchor(number))}
<section id="paper-results"><h2>Numbered paper results</h2>
{"".join(paper_sections)}
</section>
<details id="verification" class="verification"><summary>Dependency and verification notes</summary>
<p>“Paper prerequisites” records the mathematical dependencies in the paper. “Scope and formal sources” gives the precise coverage and supporting Lean declarations. The graph below follows the Lean declarations.</p>
<p>“Proved in Lean (with admitted result)” records a completed proof relative to the listed admissions. “Partially formalized” indicates a remaining mathematical proof obligation.</p>
{verification_link}
</details>
{render_dependency_graph(paper, LABELS, dependency_audit, source_link)}
</main></body></html>
'''


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=REPOSITORY)
    parser.add_argument("--output", type=Path, help="Default: <root>/progress.html")
    parser.add_argument("--record", type=Path, help="Default: <root>/docs/progress.json")
    parser.add_argument("--date", help="Displayed ISO timestamp; default is the current Hong Kong time")
    args = parser.parse_args()
    root = args.root.resolve()
    output = (args.output or root / "progress.html").resolve()
    record_path = (args.record or root / "docs" / "progress.json").resolve()
    record_text = record_path.read_text(encoding="utf-8-sig")
    record = json.loads(record_text)
    updated = args.date or datetime.now(HONG_KONG).isoformat(timespec="minutes")
    # Build the complete page before replacing the previous saved record.
    entries, sections, digest = read_entries(root)
    paper = read_paper_results(root / "docs" / "knowledge", {entry["id"]: entry for entry in entries})
    page = render_page(root, output, record, updated=updated, report=(entries, sections, digest, paper))
    supporting = [entry for entry in entries if entry.get("kind") != "topic"]
    record["progress_snapshot"] = {
        "recorded_at": updated,
        "source_digest": digest,
        "scope": "Recorded formalization; admissions and precise scopes are listed with the numbered results",
        "paper_counts": dict(Counter(item["status"] for item in paper)),
        "paper_total": len(paper),
        "counts": dict(Counter(item["status"] for item in supporting)),
        "excluded_expository_topics": len(entries) - len(supporting),
        "section_counts": {section: dict(Counter(item["status"] for item in supporting
                                                 if item["section"] == section))
                           for section in sections},
    }
    if read_entries(root)[2] != digest or record_path.read_text(encoding="utf-8-sig") != record_text:
        raise RuntimeError("Progress sources changed during preparation; the previous report is retained. Retry with stable sources.")
    output.parent.mkdir(parents=True, exist_ok=True)
    temporary = output.with_name(output.name + ".new")
    temporary.write_text(page, encoding="utf-8", newline="\n")
    temporary.replace(output)
    update_readme(root, record, paper)
    record_path.write_text(json.dumps(record, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(f"Progress page: {output}")


if __name__ == "__main__":
    main()
