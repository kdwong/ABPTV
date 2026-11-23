"""Render the source-level preservation catalogue from the immutable baseline."""
import json
from collections import Counter
from pathlib import Path

from inventory import BASE, ROOT

def read(name):
    return json.loads((ROOT / "reduction/baseline" / name).read_text(encoding="utf8"))

def main():
    entries = read("numbered-entries.json")
    declarations = read("declarations.json")
    lines = [
        "# Preservation of the numbered results of ABPTV", "",
        f"The reference revision is `{BASE}`. The catalogue covers all fourteen paper sections. "
        "The original and experimental qualified names are identical in every row. "
        "The baseline distinguishes five entries without a principal Lean witness from the entries with witnesses.",
        "", "The linked archive contains each original source module in full, including its universes, "
        "section variables, local instances, proofs and definitions. The declaration catalogue records "
        "the original name, the experimental name, the source signature, the source location and the module digest "
        "for every witness and every auxiliary declaration cited in the numbered text. "
        "[Original modules](reduction/baseline/statement-sources.zip) · "
        "[Declaration catalogue](reduction/baseline/declarations.json) · "
        "[Numbered entries](reduction/baseline/numbered-entries.json).",
        "", "The status beneath each heading reproduces the mathematical assessment at the reference revision. "
        "A theorem whose proof takes a mathematical input as an argument retains that input even when "
        "its Lean axiom report lists only the standard foundational axioms. "
        "[Direct and transitive admission records](reduction/baseline/admission-uses.json) · "
        "[Lean prerequisite paths](docs/knowledge/paper/lean-dependencies.json) · "
        "[Independent verification results](REDUCTION_PROGRESS.md).", "",
        "A written signature below is read in its original module context. "
        "In particular, the Section 8 reduction for Theorem 1.4 and the four explicit comparison hypotheses "
        "of Theorem 1.5 are declared before the displayed theorem command. "
        "[Context of Theorem 1.4](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/Theorem14.lean) · "
        "[Context of Theorem 1.5](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/Theorem15.lean)."]
    for num, entry in entries.items():
        lines.extend(["",f"## {entry['kind']} {num} — {entry['title']}","",
                      f"Reference assessment. {entry['note']}"])
        if entry.get("admissions"):
            lines.extend(["","Explicit admissions recorded for this entry include "
                          +", ".join(f"`{a}`" for a in entry["admissions"])+"."])
        for name in entry["witnesses"]:
            r = declarations[name]
            lines.extend(["",f"**{name}**", "",
                          f"The experimental declaration has the same qualified name. "
                          f"[Source module]({r['path']}).","", "```lean",r["header"],"```"])
        if not entry["witnesses"]:
            lines.extend(["","The numbered declaration mapping assigns no complete witness to this entry."])
    (ROOT/"MAIN_THEOREM_PRESERVATION.md").write_text("\n".join(lines)+"\n",encoding="utf8")
if __name__ == "__main__":
    main()
