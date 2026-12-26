"""Link every numbered assertion to its paper entry and current Lean declarations."""
from collections import defaultdict
import json
import re

from freeze import DECL
from inventory import BASE, RCG, ROOT, mask_comments

PAPER = ROOT / "docs/knowledge/paper"
HEADING = re.compile(r"^#{2,3} (\S+) (\d+\.\d+)[ \t]+[—–-][ \t]+(.+)$", re.M)
PREFIX = "Langlands.RealCoveringGroups."


def declarations(names):
    """Use the written name only when the declaration can be located uniquely."""
    matches = defaultdict(list)
    for path in sorted((ROOT / RCG).rglob("*.lean")):
        source = mask_comments(path.read_text(encoding="utf-8-sig"))
        for hit in DECL.finditer(source):
            name = hit[2].split(".")[-1]
            if name in names:
                line = source.count("\n", 0, hit.start()) + 1
                matches[name].append(f"{path.relative_to(ROOT).as_posix()}#L{line}")
    for name in sorted(names):
        if len(matches[name]) != 1:
            raise ValueError(f"Expected one source location for {name}, found {matches[name]}")
    return {name: locations[0] for name, locations in matches.items()}


def catalogue():
    status = json.loads((PAPER / "status.json").read_text(encoding="utf8"))
    numbered = json.loads((PAPER / "lean-dependency-sources.json").read_text(encoding="utf8"))["numbered"]
    if set(status) != set(numbered):
        raise ValueError("The numbering differs between the paper and the Lean catalogue.")
    names = {n.removeprefix(PREFIX) for group in numbered.values() for n in group}
    locations = declarations(names)
    lines = [
        "# Numbered results of ABPTV", "",
        f"Of the {len(numbered)} numbered entries, {sum(bool(group) for group in numbered.values())} "
        f"have Lean references to a total of {len(locations)} distinct declarations. "
        "The paper links give the mathematical assertions and their hypotheses. "
        "The Lean links include the surrounding variables and local assumptions. "
        "Each link points to the statement in its source module.", "",
        "The [assumptions](docs/knowledge/paper/admissions.md) and "
        "[proof dependencies](docs/knowledge/paper/lean-dependencies.json) record the scope of the results. "
        "An entry designated as a paper input is taken as a hypothesis. "
        "Conjectures are left open.", "",
        f"The reference revision `{BASE}` is preserved in the "
        "[original modules](reduction/baseline/statement-sources.zip), "
        "[index of source locations and checksums](reduction/baseline/declarations.json), and "
        "[original assignments](reduction/baseline/numbered-entries.json). "
        "These records retain the original names and statements for comparison.",
    ]
    seen = set()
    for section in range(1, 15):
        path = PAPER / f"{section:02}.md"
        text = path.read_text(encoding="utf-8-sig")
        lines.extend(["", f"## Section {section}", "", "| Paper entry | Lean declarations |", "| --- | --- |"])
        for match in HEADING.finditer(text):
            kind, number, title = match.groups()
            if number not in numbered or number in seen or number.split(".")[0] != str(section):
                raise ValueError(f"Unexpected heading {number} in {path.name}")
            seen.add(number)
            line = text.count("\n", 0, match.start()) + 1
            ref = f"[{kind} {number}]({path.relative_to(ROOT).as_posix()}#L{line})"
            title = title.replace("|", r"\|")
            group = list(dict.fromkeys(n.removeprefix(PREFIX) for n in numbered[number]))
            if group:
                listed = "<br>".join(f"[`{name}`]({locations[name]})" for name in group)
            else:
                listed = {"conjecture": "Conjecture", "paper-input": "Paper input"}[status[number]["coverage"]]
            lines.append(f"| {ref} · {title} | {listed} |")
    if seen != set(numbered):
        raise ValueError(f"Missing paper headings {sorted(set(numbered) - seen)}")
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    (ROOT / "MAIN_THEOREM_PRESERVATION.md").write_text(catalogue(), encoding="utf8", newline="\n")
