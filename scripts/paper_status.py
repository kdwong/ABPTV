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
    "formalized": "Definition formalized",
    "partial": "Partially formalized",
    "not-formalized": "Not formalized",
    "conjecture": "Conjecture",
}
STATUS_HELP = (
    '<p class="paper-status-help">Labels refer to the <strong>entire numbered statement</strong>. '
    '<strong>Proved in Lean</strong>: the full assertion is verified in the stated scope. '
    '<strong>Definition formalized</strong>: the definition is present; existence is a separate assertion. '
    '<strong>Partially formalized</strong>: a special case, proof step, or prerequisite is verified, '
    'and the full result remains incomplete. <strong>Not formalized</strong>: no completed '
    'formalization of this assertion is recorded. <strong>Conjecture</strong>: the paper makes '
    'no theorem claim. A written proof below does not by itself establish Lean verification.</p>'
)
STATUS_CSS = """
.paper-badge { display:inline-block; font:600 .74rem/1.5 Arial,Helvetica,sans-serif;
    border:1px solid #bfc8cf; border-radius:4px; padding:2px 8px; margin-left:.5rem;
    vertical-align:middle; white-space:nowrap; color:#47545e; background:#eef1f3; }
.paper-status-proved { color:#1d5840; background:#e7f2eb; border-color:#a8cbb6; }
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


def read_paper_results(knowledge_root: Path, entries: dict) -> list[dict]:
    """Require an explicit scope assessment; never infer it from nearby proved lemmas."""
    sources = sorted((knowledge_root / "paper").glob("[0-9][0-9].md"))
    if not sources:
        return []
    record = knowledge_root / "paper" / "status.json"
    assessments = json.loads(record.read_text(encoding="utf-8-sig"),
                             object_pairs_hook=_unique_object)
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
            coverage = assessment.get("coverage")
            if coverage not in {"complete", "partial", "none", "conjecture"}:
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
            elif coverage == "complete":
                allowed = {"proved", "formalized"} if kind == "Definition" else {"proved"}
                if all(verified) and all(entry["status"] in allowed for entry in linked):
                    status = "formalized" if kind == "Definition" else "proved"
                else:
                    status = "partial" if any(verified) else "not-formalized"
                    note = "The linked records do not currently certify completion of this statement."
            elif coverage == "partial" and any(verified):
                status = "partial"
            results.append({"number": number, "name": match[1], "title": match[3],
                            "section": heading[1], "section_title": heading[0].strip()[2:],
                            "source": source, "status": status, "note": note, "nodes": linked})
    unused = set(assessments) - {item["number"] for item in results}
    if unused:
        raise ValueError(f"Paper statuses without a numbered statement: {sorted(unused)}")
    return results


def status_badge(item: dict) -> str:
    return (f'<span class="paper-badge paper-status-{item["status"]}" '
            f'title="{escape(item["note"], quote=True)}">{LABELS[item["status"]]}</span>')


def status_counts(items: list[dict]) -> str:
    counts = Counter(item["status"] for item in items)
    return '<div class="paper-status-counts" aria-label="Numbered paper statuses">' + ''.join(
        f'<span><strong>{counts[status]}</strong> '
        f'<span class="paper-badge paper-status-{status}">{label}</span></span>'
        for status, label in LABELS.items() if counts[status]) + '</div>'
