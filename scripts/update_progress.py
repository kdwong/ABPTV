#!/usr/bin/env python3
"""Write a self-contained offline progress page from the mathematical entries."""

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
    from .paper_status import STATUS_CSS, STATUS_HELP, read_paper_results, status_badge, status_counts
else:
    from paper_status import STATUS_CSS, STATUS_HELP, read_paper_results, status_badge, status_counts

REPOSITORY = Path(__file__).resolve().parents[1]
TOPIC = "RepresentationTheory.RealCoveringGroups"
HONG_KONG = timezone(timedelta(hours=8), "HKT")


def read_entries(root: Path) -> tuple[list[dict], dict[str, str], str]:
    """Read exact recorded statuses, rejecting missing or duplicate identities."""
    knowledge = root / "docs" / "knowledge"
    sections = {}
    for path in sorted((knowledge / "nodes" / TOPIC).glob("*/topics.md")):
        heading = path.read_text(encoding="utf-8-sig").splitlines()[0]
        sections[path.parent.name] = heading.lstrip("# ").strip()
    entries, identities, digest = [], set(), sha256()
    for area in ("nodes", "staged"):
        folder = knowledge / area / TOPIC
        for path in sorted(folder.rglob("*.md")):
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
            relative = path.relative_to(folder)
            section = relative.parts[0] if len(relative.parts) > 1 else "other"
            sections.setdefault(section, "Other entries" if section == "other" else
                                section.replace("_", " "))
            source = path.relative_to(root).as_posix()
            digest.update(source.encode("utf-8") + b"\0" + raw + b"\0")
            entries.append({"id": metadata["id"], "title": metadata["title"],
                            "status": metadata["status"], "section": section,
                            "source": source,
                            "declarations": (metadata.get("lean") or {}).get("declarations", [])})
    for path in sorted((knowledge / "paper").glob("*")):
        if path.suffix in {".md", ".json"}:
            digest.update(path.relative_to(root).as_posix().encode("utf-8") + b"\0" +
                          path.read_bytes() + b"\0")
    entries.sort(key=lambda item: (item["section"], item["title"].casefold(), item["id"]))
    return entries, dict(sorted(sections.items())), digest.hexdigest()


def badge(status: str) -> str:
    safe_class = re.sub(r"[^a-z0-9_-]", "-", status.casefold())
    return f'<span class="badge status-{safe_class}">{escape(status)}</span>'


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
        complete = (all(by_number[number]["status"] in {"proved", "formalized"}
                        for number in numbers) if numbers else milestone.get("complete", False))
        rows.append({**milestone, "complete": complete})
    return rows


def update_readme(root: Path, record: dict) -> None:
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
    entries, _, _ = read_entries(root)
    paper = read_paper_results(root / "docs" / "knowledge", {item["id"]: item for item in entries})
    checklist = "\n".join(f'- [{"x" if item["complete"] else " "}] **{item["id"]}** '
                          f'{item["title"]}' for item in milestone_rows(record, paper))
    updated = text.split(start)[0] + start + "\n\n" + checklist + "\n\n" + end + text.split(end)[1]
    if updated != text:
        path.write_text(updated, encoding="utf-8", newline="\n")


def render_page(root: Path, output: Path, record: dict, *, updated: str) -> str:
    entries, sections, digest = read_entries(root)
    paper = read_paper_results(root / "docs" / "knowledge",
                              {entry["id"]: entry for entry in entries})
    counts = Counter(item["status"] for item in entries)
    statuses = sorted(counts, key=lambda status: (
        ["proved", "formalized", "staged", "admitted"].index(status)
        if status in {"proved", "formalized", "staged", "admitted"} else 99, status))

    def source_link(item: dict) -> str:
        target = os.path.relpath(root / item["source"], output.parent).replace("\\", "/")
        return quote(target, safe="/._-")

    def result_title(item: dict) -> str:
        return f'<a href="{source_link(item)}">{escape(item["title"])}</a>'

    milestones = milestone_rows(record, paper)
    checklist = ''.join(
        f'<li data-milestone="{escape(item["id"], quote=True)}" '
        f'data-complete="{str(item["complete"]).lower()}">'
        f'<span class="milestone-check" role="img" '
        f'aria-label="{"Complete" if item["complete"] else "Incomplete"}">'
        f'{"✓" if item["complete"] else "□"}</span>'
        f'<span><strong>{escape(item["id"])}</strong> {escape(item["title"])}</span></li>'
        for item in milestones)
    milestone_section = ('<section id="milestones"><h2>Milestones</h2>'
                         f'<ul class="milestones">{checklist}</ul></section>' if milestones else '')
    paper_sections = []
    for section in dict.fromkeys(item["section"] for item in paper):
        selected = [item for item in paper if item["section"] == section]
        rows = []
        for item in selected:
            href = source_link({"source": item["source"].relative_to(root).as_posix()})
            rows.append(f'<li data-paper-result="{item["number"]}" '
                        f'data-paper-status="{item["status"]}"><a href="{href}">'
                        f'{escape(item["name"])}</a> {status_badge(item)}'
                        f'<p>{escape(item["title"])}. {escape(item["note"])}</p></li>')
        paper_sections.append(f'<details id="paper-section-{section}"><summary>{escape(selected[0]["section_title"])}</summary>'
                              f'{status_counts(selected)}<ul>{"".join(rows)}</ul></details>')
    paper_index = ('<section id="paper-results" class="paper-numbered"><h2>Numbered paper results</h2>'
                   f'{status_counts(paper)}{STATUS_HELP}{"".join(paper_sections)}</section>' if paper else '')

    count_cards = ''.join(f'<div><strong>{counts[status]}</strong>{badge(status)}</div>'
                          for status in statuses)
    table_head = ''.join(f'<th scope="col">{escape(status)}</th>' for status in statuses)
    table_rows, staged_sections = [], []
    for section, title in sections.items():
        selected = [item for item in entries if item["section"] == section]
        section_counts = Counter(item["status"] for item in selected)
        cells = ''.join(f'<td>{section_counts[status]}</td>' for status in statuses)
        number = section.split("_", 1)[0].lstrip("0")
        catalogue = f"docs/knowledge/nodes/{TOPIC}/{section}/topics.md"
        href = (f"#paper-section-{number}" if any(item["section"] == number for item in paper)
                else source_link({"source": catalogue}) if (root / catalogue).is_file() else None)
        heading = f'<a href="{href}">{escape(title)}</a>' if href else escape(title)
        table_rows.append(f'<tr><th scope="row">{heading}</th>{cells}</tr>')
        staged = [item for item in selected if item["status"] == "staged"]
        if staged:
            titles = ''.join(f'<li>{result_title(item)}</li>' for item in staged)
            staged_sections.append(
                f'<details><summary>{escape(title)} <span class="muted">({len(staged)})</span>'
                f'</summary><ul>{titles}</ul></details>')
    staged_index = ''.join(staged_sections) or '<p>No entries are currently staged.</p>'
    title = escape(record.get("title", "ABPTV progress"))
    return f'''<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="description" content="Offline record of ABPTV mathematical progress and Lean proof statuses.">
<meta name="source-digest" content="{digest}">
<title>{title}</title>
<style>
{STATUS_CSS}
:root {{color-scheme:light; --ink:#252c32; --muted:#626d75; --paper:#fbfaf7; --line:#dddcd5; --accent:#28564f}}
* {{box-sizing:border-box}}
body {{margin:0; background:var(--paper); color:var(--ink); font:16px/1.65 Georgia,"Times New Roman",serif}}
main {{max-width:1120px; margin:auto; padding:44px 32px 70px}}
a {{color:var(--accent); text-underline-offset:3px; overflow-wrap:anywhere}}
a:hover {{color:#122f2b}}
h1,h2,h3,p {{margin-top:0}}
h1 {{font-weight:normal; font-size:clamp(2.5rem,6vw,4rem); line-height:1.1; margin-bottom:16px}}
h2 {{font-weight:normal; font-size:1.65rem; margin-bottom:16px}}
h3 {{font-size:1.03rem; line-height:1.5; margin-bottom:7px}}
header {{border-bottom:2px solid var(--ink); padding-bottom:28px; margin-bottom:28px}}
.muted,time,.badge,.counts,.summary-table {{font-family:Arial,Helvetica,sans-serif}}
.muted {{color:var(--muted); font-size:.84rem}}
nav {{font-family:Arial,Helvetica,sans-serif; display:flex; flex-wrap:wrap; gap:18px; font-size:.88rem; margin-top:18px}}
.counts {{display:flex; flex-wrap:wrap; gap:36px; padding:4px 0 27px; border-bottom:1px solid var(--line)}}
.counts div {{display:flex; align-items:center; gap:10px}}
.counts strong {{font:normal 2rem Georgia,serif}}
.badge {{display:inline-block; font-size:.75rem; line-height:1.5; padding:3px 9px; border:1px solid #cbd0d2; border-radius:5px; color:#4a565e; background:#edf0f1; white-space:nowrap}}
.status-proved,.status-passed {{color:#215447; background:#e5efe9; border-color:#c3d9cb}}
.status-formalized {{color:#34516f; background:#e9eef5; border-color:#cbd7e7}}
.status-staged,.status-pending {{color:#806225; background:#f7efdb; border-color:#e9d8ae}}
#milestones {{margin-bottom:36px}}
.milestones {{list-style:none; padding:0; margin:0}}
.milestones li {{display:flex; gap:12px; padding:8px 0; border-bottom:1px solid var(--line)}}
.milestone-check {{flex:0 0 20px; font-family:Arial,Helvetica,sans-serif; color:var(--muted)}}
[data-complete="true"] .milestone-check {{color:var(--accent)}}
.table-wrap {{overflow-x:auto}}
.summary-table {{width:100%; border-collapse:collapse; font-size:.82rem; margin-bottom:17px}}
.summary-table th,.summary-table td {{padding:9px 12px; border-bottom:1px solid var(--line); text-align:right}}
.summary-table th:first-child {{text-align:left; padding-left:0}}
.summary-table thead th {{border-bottom:2px solid #9da6a7; font-weight:normal; color:var(--muted)}}
.summary-table tbody th {{font-weight:normal}}
.legend {{max-width:900px; color:var(--muted); font-size:.88rem; margin-bottom:35px}}
#staged {{margin-bottom:36px}}
#staged details {{border-bottom:1px solid var(--line)}}
#staged summary {{cursor:pointer; padding:9px 0}}
#staged ul {{margin:0 0 12px; padding-left:24px}}
#staged li {{margin-bottom:4px}}
@media(max-width:760px) {{.summary-table {{min-width:620px; table-layout:fixed}} .summary-table th:first-child {{width:240px}} main {{padding:28px 18px 45px}} .counts {{gap:15px 25px}}}}
@media print {{nav {{display:none}} body {{background:white}} main {{max-width:none; padding:0}} a {{color:inherit}} .milestones li {{break-inside:avoid}}}}
</style>
</head>
<body><main>
<header>
<h1>{title}</h1>
<p class="muted">Updated <time datetime="{escape(updated, quote=True)}">{escape(updated)}</time> · Available offline</p>
<nav aria-label="Progress page">{'<a href="#milestones">Milestones</a>' if milestones else ''}{'<a href="#paper-results">Numbered results</a>' if paper else ''}<a href="#sections">Supporting results</a><a href="#staged">Staged theorems</a></nav>
</header>
{milestone_section}
{paper_index}
<section id="sections"><h2>Supporting results by paper section</h2>
<p class="muted">These totals count supporting mathematical entries. One numbered paper result may use several entries.</p>
<div class="counts" aria-label="Recorded mathematical statuses">{count_cards}</div>
<div class="table-wrap"><table class="summary-table"><thead><tr><th scope="col">Section</th>{table_head}</tr></thead><tbody>{''.join(table_rows)}</tbody></table></div>
<p class="legend">Lean proof status: <strong>proved</strong> — the stated assertion is verified; <strong>formalized</strong> — a definition is verified; <strong>staged</strong> — incomplete; <strong>admitted</strong> — included without a proof claim. Section totals do not assert completion.</p>
</section>
<section id="staged"><h2>Staged theorems and definitions</h2>
<p class="muted">Expand a section to see its staged entries and open their local sources.</p>
{staged_index}
</section>
</main>
</body></html>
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
    record = json.loads(record_path.read_text(encoding="utf-8-sig"))
    updated = args.date or datetime.now(HONG_KONG).isoformat(timespec="minutes")
    # Build the complete page before replacing the previous saved record.
    page = render_page(root, output, record, updated=updated)
    output.parent.mkdir(parents=True, exist_ok=True)
    temporary = output.with_name(output.name + ".new")
    temporary.write_text(page, encoding="utf-8", newline="\n")
    temporary.replace(output)
    update_readme(root, record)
    print(f"Offline progress page: {output}")


if __name__ == "__main__":
    main()
