"""Evidence and scope of Lean coverage for the numbered ABPTV statements."""

from collections import Counter
from html import escape
import json
from pathlib import Path
import re


SECTION = re.compile(r"\A# (\d+)\. ([^\n]+)\n")
RESULT = re.compile(
    r"^#{2,3} ((?:Definition|Lemma|Proposition|Theorem|Corollary|Conjecture) "
    r"(\d+\.\d+)) — ([^\n]+)$", re.M
)
LABELS = {
    "proved": "Proved in Lean",
    "proved-with-admissions": "Proved in Lean (with admitted result)",
    "formalized": "Definition formalized",
    "partial": "Partially formalized",
    "not-formalized": "Not formalized",
    "conjecture": "Conjecture",
    "paper-input": "Accepted paper input (unproved)",
}
STATUS_HELP = (
    '<p class="paper-status-help">Labels refer to the <strong>entire numbered statement</strong>. '
    '<strong>Proved in Lean</strong>: a complete proof is recorded for the assertion in the stated scope. '
    '<strong>Proved in Lean (with admitted result)</strong>: a complete proof is recorded '
    'relative to the listed admissions. '
    '<strong>Definition formalized</strong>: the definition is present; any accompanying existence '
    'or uniqueness assertion is assessed explicitly in the note. '
    '<strong>Partially formalized</strong>: a special case, proof step, or prerequisite is recorded as verified, '
    'and the full result remains incomplete. <strong>Not formalized</strong>: no completed '
    'formalization of this assertion is recorded. <strong>Conjecture</strong>: the paper makes '
    'no theorem claim. <strong>Accepted paper input (unproved)</strong>: accepted as an assumption, not verified in Lean. '
    'These labels report the cited records; they do not constitute a fresh verification of the complete project. '
    'A written proof below does not by itself establish Lean verification.</p>'
)
STATUS_CSS = """
.paper-badge { display:inline-block; font:600 .74rem/1.5 Arial,Helvetica,sans-serif;
    border:1px solid #bfc8cf; border-radius:4px; padding:2px 8px; margin-left:.5rem;
    vertical-align:middle; white-space:nowrap; color:#47545e; background:#eef1f3; }
.paper-status-proved { color:#1d5840; background:#e7f2eb; border-color:#a8cbb6; }
.paper-status-proved-with-admissions { color:#1d5840; background:#e7f2eb; border-color:#a8cbb6; white-space:normal; }
.paper-status-formalized { color:#294e75; background:#eaf0f8; border-color:#afc4df; }
.paper-status-partial { color:#74500c; background:#fff4da; border-color:#d8bc78; }
.paper-status-conjecture { color:#65427e; background:#f4eefa; border-color:#cbb6dd; }
.paper-status-help, .paper-coverage { font-size:.9rem; line-height:1.55; color:#495764; }
.paper-coverage { border-left:3px solid #c4cdd2; padding:.35rem .8rem; }
.paper-status-counts { display:flex; flex-wrap:wrap; gap:.6rem 1.1rem; margin:1rem 0; }
.paper-status-counts > span { white-space:nowrap; }
.paper-status-counts strong { font-size:1.15rem; }
.paper-result-list li { padding:.3rem 0; }
.paper-numbered details { margin:.7rem 0; border-bottom:1px solid #d9dfe3; }
.paper-numbered summary { cursor:pointer; padding:.6rem 0; font-weight:600; }
.paper-numbered ul { padding-left:1.3rem; }
.paper-numbered li { margin:.8rem 0; }
.paper-numbered li p { margin:.3rem 0; font-size:.87rem; color:#495764; }
@media print { .paper-badge { border-color:currentColor; } }
"""


def _unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"Duplicate paper status: {key}")
        result[key] = value
    return result


def read_admissions(knowledge_root: Path) -> dict:
    path = knowledge_root / "paper" / "admissions.json"
    if not path.exists():
        return {}
    records = json.loads(path.read_text(encoding="utf-8-sig"), object_pairs_hook=_unique_object)
    admissions = {}
    for record in records:
        identity = record.get("id")
        if not isinstance(identity, str) or not identity or identity in admissions:
            raise ValueError(f"Invalid or duplicate admission: {identity}")
        if any(not isinstance(record.get(key), str) or not record[key].strip()
               for key in ("title", "statement")):
            raise ValueError(f"Missing admission statement: {identity}")
        admissions[identity] = record
    return admissions


def _admitted_results(assessment: dict, admissions: dict) -> list[str]:
    identities = assessment.get("admissions", [])
    if (not isinstance(identities, list) or any(not isinstance(value, str) for value in identities)
            or len(identities) != len(set(identities))
            or any(value not in admissions for value in identities)):
        raise ValueError("Invalid admitted-result reference")
    return identities


def read_paper_results(knowledge_root: Path, entries: dict) -> list[dict]:
    """Require an explicit scope assessment; never infer it from nearby proved lemmas."""
    sources = sorted((knowledge_root / "paper").glob("[0-9][0-9].md"))
    if not sources:
        return []
    record = knowledge_root / "paper" / "status.json"
    assessments = json.loads(record.read_text(encoding="utf-8-sig"),
                             object_pairs_hook=_unique_object)
    admissions = read_admissions(knowledge_root)
    results = []
    for source in sources:
        text = source.read_text(encoding="utf-8-sig")
        heading = SECTION.match(text)
        if heading is None or int(source.stem) != int(heading[1]):
            raise ValueError(f"Invalid paper section heading in {source}")
        matches = list(RESULT.finditer(text))
        numbers = [tuple(map(int, match[2].split("."))) for match in matches]
        if numbers != sorted(set(numbers)) or any(n[0] != int(heading[1]) for n in numbers):
            raise ValueError(f"Numbered results are out of order in {source}")
        for match in matches:
            number, kind = match[2], match[1].split()[0]
            if number not in assessments:
                raise ValueError(f"Missing paper status: {number}")
            assessment = assessments[number]
            admitted = _admitted_results(assessment, admissions)
            coverage = assessment.get("coverage")
            if coverage not in {"complete", "partial", "none", "conjecture", "paper-input"}:
                raise ValueError(f"Invalid paper coverage: {number}")
            if not assessment.get("note", "").strip():
                raise ValueError(f"Missing scope explanation: {number}")
            identities = assessment.get("nodes", [])
            if not isinstance(identities, list) or len(identities) != len(set(identities)):
                raise ValueError(f"Invalid evidence list: {number}")
            linked = []
            for identity in identities:
                identity = identity if "." in identity else f"unitary_shimura.{identity}"
                if identity not in entries:
                    raise ValueError(f"Missing paper evidence for {number}: {identity}")
                linked.append(entries[identity])
            if (kind == "Conjecture") != (coverage == "conjecture"):
                raise ValueError(f"Conjecture coverage disagrees with the statement: {number}")
            verified = []
            for entry in linked:
                if "lean_refs" in entry:
                    refs = entry["lean_refs"]
                    has_proof = bool(refs) and all(ref.get("status") == "resolved" and
                                                  not ref.get("has_sorry") for ref in refs)
                else:
                    has_proof = bool(entry.get("declarations"))
                verified.append(has_proof and entry["status"] in {"proved", "formalized"})
            if coverage in {"complete", "partial"} and not linked:
                raise ValueError(f"Missing paper evidence: {number}")
            status = "not-formalized"
            note = assessment["note"]
            if coverage == "conjecture":
                status = "conjecture"
            elif coverage == "paper-input":
                status = "paper-input"
            elif coverage == "complete":
                allowed = {"proved", "formalized"} if kind == "Definition" else {"proved"}
                if all(verified) and all(entry["status"] in allowed for entry in linked):
                    status = "formalized" if kind == "Definition" else "proved"
                else:
                    status = "partial" if any(verified) else "not-formalized"
                    note = "The linked records do not currently certify completion of this statement."
            elif coverage == "partial" and any(verified):
                status = "partial"
            parts = []
            for part in assessment.get("proved_parts", []):
                if not part.get("name") or not part.get("note") or not part.get("nodes"):
                    raise ValueError(f"Missing proved-part scope or evidence: {number}")
                part_admissions = _admitted_results(part, admissions)
                part_nodes = {value if "." in value else f"unitary_shimura.{value}"
                              for value in part["nodes"]}
                certified = {entry["id"] for entry, valid in zip(linked, verified)
                             if valid and entry["status"] == "proved"}
                if not part_nodes <= certified:
                    raise ValueError(f"Incomplete evidence for proved part: {number}")
                parts.append({**part, "admissions": part_admissions,
                              "status": "proved-with-admissions" if part_admissions else "proved"})
            if status == "proved" and admitted:
                status = "proved-with-admissions"
            results.append({"number": number, "name": match[1], "title": match[3],
                            "section": heading[1], "section_title": heading[0].strip()[2:],
                            "source": source, "status": status, "note": note, "nodes": linked,
                            "dependencies": assessment.get("depends_on", []),
                            "dependencies_reviewed": "depends_on" in assessment,
                            "dependency_note": assessment.get("dependency_note", ""),
                            "admissions": admitted, "proved_parts": parts})
    unused = set(assessments) - {item["number"] for item in results}
    if unused:
        raise ValueError(f"Paper statuses without a numbered statement: {sorted(unused)}")
    by_number = {item["number"]: item for item in results}
    prerequisites = {}
    for item in results:
        seen = set()
        for dependency in item["dependencies"]:
            target = dependency if isinstance(dependency, str) else dependency.get("number")
            if target not in by_number or target == item["number"] or target in seen:
                raise ValueError(f"Invalid paper dependency for {item['number']}: {target}")
            if isinstance(dependency, dict) and "order_justification" in dependency:
                reason = dependency["order_justification"]
                if not isinstance(reason, str) or not reason.strip():
                    raise ValueError(f"Missing dependency-order justification for {item['number']}: {target}")
            seen.add(target)
        prerequisites[item["number"]] = seen

    done, active = set(), set()

    def visit(number):
        if number in active:
            raise ValueError(f"Circular paper prerequisites at {number}")
        if number in done:
            return
        active.add(number)
        for dependency in prerequisites[number]:
            visit(dependency)
        active.remove(number)
        done.add(number)

    for number in prerequisites:
        visit(number)
    for item in results:
        if item["section"] == "1":
            continue
        justified = {dependency["number"] for dependency in item["dependencies"]
                     if isinstance(dependency, dict) and dependency.get("order_justification")}
        pending, seen = list(prerequisites[item["number"]]), set()
        while pending:
            target = pending.pop()
            if target in seen:
                continue
            seen.add(target)
            previous = by_number[target]
            if previous["name"].startswith("Definition "):
                pending.extend(prerequisites[target])
            elif int(previous["section"]) > int(item["section"]) and target not in justified:
                raise ValueError(f"Later-section theorem prerequisite for {item['number']}: {target}")
    return results


def admission_links(item: dict, admissions: dict, href) -> str:
    links = [f'<a href="{escape(href(identity), quote=True)}">'
             f'{escape(admissions[identity]["title"])}</a>'
             for identity in item.get("admissions", [])]
    return ('<p class="dependencies"><strong>Admitted results:</strong> ' +
            '; '.join(links) + '</p>') if links else ''


def proved_parts(item: dict, admissions: dict, admission_href) -> str:
    return ''.join(
        '<div class="proved-part">'
        f'<p><strong>{escape(part["name"])}</strong> {status_badge(part)}</p>'
        f'<p>{escape(part["note"])}</p>{admission_links(part, admissions, admission_href)}</div>'
        for part in item.get("proved_parts", []))


def admissions_list(admissions: dict, results: list[dict], result_href) -> str:
    rows = []
    theta_rows = []
    for identity, admission in admissions.items():
        uses = []
        for item in results:
            scopes = ([item["name"]] if identity in item.get("admissions", []) else [])
            scopes.extend(f'{item["name"]} ({part["name"].lower()})'
                          for part in item.get("proved_parts", [])
                          if identity in part.get("admissions", []))
            uses.extend(f'<a href="{escape(result_href(item["number"]), quote=True)}">'
                        f'{escape(scope)}</a>' for scope in scopes)
        title = escape(admission["title"])
        if admission.get("number"):
            title = f'<a href="{escape(result_href(admission["number"]), quote=True)}">{title}</a>'
        target = theta_rows if admission.get("group") == "theta-correspondence" else rows
        target.append(f'<li id="admission-{escape(identity, quote=True)}"><strong>{title}.</strong> '
                    f'{escape(admission["statement"])} '
                    f'<span class="admission-uses"><strong>Direct uses:</strong> {"; ".join(uses)}.</span></li>')
    theta = ('<li id="theta-assumptions">'
             '<strong>Some assumed facts in theta-correspondence.</strong>'
             '<ol class="admissions">' + ''.join(theta_rows) + '</ol></li>') if theta_rows else ''
    return ('<details id="admitted-results"><summary>Admitted results</summary>'
            '<ol class="admissions">' + ''.join(rows) + theta + '</ol></details>') if rows or theta_rows else ''


def status_badge(item: dict) -> str:
    return (f'<span class="paper-badge paper-status-{item["status"]}" '
            f'title="{escape(item["note"], quote=True)}">{LABELS[item["status"]]}</span>')


def status_counts(items: list[dict]) -> str:
    counts = Counter(item["status"] for item in items)
    return '<div class="paper-status-counts" aria-label="Numbered paper statuses">' + ''.join(
        f'<span><strong>{counts[status]}</strong> '
        f'<span class="paper-badge paper-status-{status}">{label}</span></span>'
        for status, label in LABELS.items() if counts[status]) + '</div>'
