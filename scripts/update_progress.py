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

    def result_row(item: dict) -> str:
        return (f'<li class="result" data-section="{escape(item["section"], quote=True)}" '
                f'data-status="{escape(item["status"], quote=True)}">'
                f'{result_title(item)}{badge(item["status"])}</li>')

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
        paper_sections.append(f'<details><summary>{escape(selected[0]["section_title"])}</summary>'
                              f'{status_counts(selected)}<ul>{"".join(rows)}</ul></details>')
    paper_index = ('<section id="paper-results" class="paper-numbered"><h2>Numbered paper results</h2>'
                   f'{status_counts(paper)}{STATUS_HELP}{"".join(paper_sections)}</section>' if paper else '')

    count_cards = ''.join(f'<div><strong>{counts[status]}</strong>{badge(status)}</div>'
                          for status in statuses)
    table_head = ''.join(f'<th scope="col">{escape(status)}</th>' for status in statuses)
    table_rows, section_results, staged_sections = [], [], []
    for section, title in sections.items():
        selected = [item for item in entries if item["section"] == section]
        section_counts = Counter(item["status"] for item in selected)
        cells = ''.join(f'<td>{section_counts[status]}</td>' for status in statuses)
        table_rows.append(f'<tr><th scope="row"><a href="#{quote(section)}">'
                          f'{escape(title)}</a></th>{cells}</tr>')
        note = ('<p class="muted">The outstanding petite-constituent assertion is recorded '
                'in Section 12.</p>' if not selected and section.startswith(("09_", "11_")) else '')
        section_results.append(
            f'<section class="results-section" id="{escape(section, quote=True)}">'
            f'<h3>{escape(title)}</h3>{note}<ul>{"".join(result_row(item) for item in selected)}</ul>'
            '</section>')
        staged = [item for item in selected if item["status"] == "staged"]
        if staged:
            titles = ''.join(f'<li>{result_title(item)}</li>' for item in staged)
            staged_sections.append(
                f'<details><summary>{escape(title)} <span class="muted">({len(staged)})</span>'
                f'</summary><ul>{titles}</ul></details>')
    staged_index = ''.join(staged_sections) or '<p>No entries are currently staged.</p>'
    status_options = ''.join(f'<option value="{escape(status, quote=True)}">{escape(status)}</option>'
                             for status in statuses)
    section_options = ''.join(f'<option value="{escape(section, quote=True)}">{escape(title)}</option>'
                              for section, title in sections.items())
    events = ''.join(f'<li><time datetime="{escape(event["date"], quote=True)}">'
                     f'{escape(event["date"])}</time><div><h3>{escape(event["title"])}</h3>'
                     f'<p>{escape(event["description"])}</p></div></li>'
                     for event in record.get("events", [])[:3])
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
.eyebrow,.muted,time,.controls,label,.badge,.counts,.summary-table {{font-family:Arial,Helvetica,sans-serif}}
.eyebrow {{color:var(--muted); font-size:.74rem; letter-spacing:.12em; text-transform:uppercase; margin-bottom:12px}}
.muted {{color:var(--muted); font-size:.84rem}}
nav {{font-family:Arial,Helvetica,sans-serif; display:flex; flex-wrap:wrap; gap:18px; font-size:.88rem; margin-top:18px}}
.counts {{display:flex; flex-wrap:wrap; gap:36px; padding:4px 0 27px; border-bottom:1px solid var(--line)}}
.counts div {{display:flex; align-items:center; gap:10px}}
.counts strong {{font:normal 2rem Georgia,serif}}
.badge {{display:inline-block; font-size:.75rem; line-height:1.5; padding:3px 9px; border:1px solid #cbd0d2; border-radius:5px; color:#4a565e; background:#edf0f1; white-space:nowrap}}
.status-proved,.status-passed {{color:#215447; background:#e5efe9; border-color:#c3d9cb}}
.status-formalized {{color:#34516f; background:#e9eef5; border-color:#cbd7e7}}
.status-staged,.status-pending {{color:#806225; background:#f7efdb; border-color:#e9d8ae}}
.recent {{margin:28px 0 36px}}
.timeline {{padding:0; margin:0; list-style:none}}
.timeline li {{display:grid; grid-template-columns:84px 1fr; gap:15px; padding:13px 0; border-top:1px solid var(--line)}}
.timeline time {{font-size:.75rem; color:var(--muted); padding-top:3px}}
.timeline p {{font-size:.9rem; line-height:1.55; margin:0}}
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
.controls {{display:flex; gap:12px; flex-wrap:wrap; align-items:flex-end; margin:18px 0 8px}}
label {{font-size:.76rem; color:var(--muted); display:block}}
input,select {{display:block; min-height:42px; margin-top:5px; border:1px solid #bac1c1; border-radius:4px; padding:8px 10px; background:white; color:var(--ink); font:14px Arial,sans-serif; max-width:100%}}
.search {{flex:1; min-width:190px}}
.search input {{width:100%}}
.results-section {{margin-top:28px}}
.results-section h3 {{font-size:1.1rem; border-bottom:1px solid var(--line); padding-bottom:9px}}
.results-section ul {{list-style:none; margin:0; padding:0}}
.result {{display:flex; justify-content:space-between; align-items:baseline; gap:20px; padding:9px 0; border-bottom:1px solid #eae9e2; font-size:.94rem}}
.result a {{text-decoration:none}}
.result a:hover {{text-decoration:underline}}
[hidden] {{display:none!important}}
@media(max-width:760px) {{.summary-table {{min-width:620px; table-layout:fixed}} .summary-table th:first-child {{width:240px}} main {{padding:28px 18px 45px}} .counts {{gap:15px 25px}} .timeline li {{grid-template-columns:75px 1fr; gap:10px}} .controls>label {{width:100%}} .controls select {{width:100%}} .result {{font-size:.9rem; gap:12px}}}}
@media print {{.controls,nav {{display:none}} body {{background:white}} main {{max-width:none; padding:0}} a {{color:inherit}} .result {{break-inside:avoid}}}}
</style>
</head>
<body><main>
<header>
<h1>{title}</h1>
<p class="muted">Updated <time datetime="{escape(updated, quote=True)}">{escape(updated)}</time> · {len(entries)} mathematical entries · Available offline</p>
<nav aria-label="Progress page">{'<a href="#paper-results">Numbered results</a>' if paper else ''}<a href="#recent">Recent progress</a><a href="#sections">Supporting results</a><a href="#staged">Staged theorems</a><a href="#results">All supporting entries</a></nav>
</header>
{paper_index}
<section class="recent" id="recent"><h2>Recent progress</h2><ol class="timeline">{events}</ol></section>
<section id="sections"><h2>Supporting results by paper section</h2>
<p class="muted">These totals count supporting mathematical entries. One numbered paper result may use several entries.</p>
<div class="counts" aria-label="Recorded mathematical statuses">{count_cards}</div>
<div class="table-wrap"><table class="summary-table"><thead><tr><th scope="col">Section</th>{table_head}</tr></thead><tbody>{''.join(table_rows)}</tbody></table></div>
<p class="legend">Lean proof status is retained exactly as recorded in each mathematical entry. <strong>proved</strong>: the stated assertion is proved, with all its hypotheses. <strong>formalized</strong>: a definition is formalized; existence is a separate assertion. <strong>staged</strong>: the assertion remains proposed. <strong>admitted</strong>: the entry is included in the blueprint; this label alone does not assert a Lean proof. Empty section counts do not assert completion.</p>
</section>
<section id="staged"><h2>Staged theorems and definitions</h2>
<p class="muted">Expand a section to see its staged entries and open their local sources.</p>
{staged_index}
</section>
<section id="results"><h2>All supporting entries</h2>
<div class="controls" id="filters" hidden>
<label class="search">Find a result<input id="search" type="search" placeholder="Title or mathematical subject" autocomplete="off"></label>
<label>Lean proof status<select id="status"><option value="">All statuses</option>{status_options}</select></label>
<label>Paper section<select id="section"><option value="">All sections</option>{section_options}</select></label>
</div>
<p class="muted" id="result-count" aria-live="polite">{len(entries)} entries. Links open the local mathematical sources.</p>
<noscript><p class="muted">All entries are listed below. Searching requires JavaScript.</p></noscript>
{''.join(section_results)}
<p id="empty" class="muted" hidden>No matching entries.</p>
</section>
</main>
<script>
(() => {{
  const rows = [...document.querySelectorAll('.result')];
  const groups = [...document.querySelectorAll('.results-section')];
  const search = document.getElementById('search');
  const status = document.getElementById('status');
  const section = document.getElementById('section');
  function filter() {{
    const query = search.value.trim().toLocaleLowerCase();
    let count = 0;
    for (const row of rows) {{
      const matches = (!query || row.textContent.toLocaleLowerCase().includes(query)) &&
        (!status.value || row.dataset.status === status.value) &&
        (!section.value || row.dataset.section === section.value);
      row.hidden = !matches;
      if (matches) count++;
    }}
    for (const group of groups) {{
      group.hidden = ![...group.querySelectorAll('.result')].some(row => !row.hidden);
    }}
    document.getElementById('result-count').textContent = `${{count}} of ${{rows.length}} entries. Links open the local mathematical sources.`;
    document.getElementById('empty').hidden = count !== 0;
  }}
  search.addEventListener('input', filter);
  status.addEventListener('change', filter);
  section.addEventListener('change', filter);
  document.getElementById('filters').hidden = false;
}})();
</script>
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
    print(f"Offline progress page: {output}")


if __name__ == "__main__":
    main()
