"""Compare the frozen declarations for which both independent Lake builds have produced artifacts."""
import argparse
import json
import subprocess
import sys
from pathlib import Path
from inventory import ROOT, save_json

def ready(root, module):
    path = root / ".lake/build/lib/lean" / (module.replace(".", "/") + ".olean")
    source = root / (module.replace(".", "/") + ".lean")
    return (source.is_file() and path.is_file() and path.with_suffix(".trace").is_file()
            and path.stat().st_mtime >= source.stat().st_mtime)

def batch(source, output, modules, names):
    spec = output.with_suffix(".spec.json")
    save_json(spec, {"modules": modules, "names": names, "all_in": []})
    subprocess.run(["lake", "env", "lean", "--run", str(ROOT/"reduction/ExportTypes.lean"),
                    str(spec), str(output)], cwd=source, check=True)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("before", type=Path)
    parser.add_argument("after", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    before, after, work, output = (p.resolve() for p in (args.before, args.after, args.work, args.output))
    work.mkdir(exist_ok=True, parents=True)
    output.mkdir(exist_ok=True, parents=True)
    records = json.loads((ROOT/"reduction/baseline/declarations.json").read_text(encoding="utf8"))
    catalogue_size = len(records)
    disposition = ROOT / "reduction/verification/proposition-8-1/supplementary-results.json"
    retired = set(json.loads(disposition.read_text(encoding="utf8"))["retired_reference_auxiliary_names"]) if disposition.is_file() else set()
    absent = {n for n, rec in records.items() if not (after / rec["path"].removeprefix("lean/")).is_file()}
    if absent != retired:
        raise ValueError(f"Unexpected differences between the source disposition and the checkout: {absent ^ retired}")
    records = {n: rec for n, rec in records.items() if n not in retired}
    modules = sorted({r["module"] for r in records.values()})
    chosen = [m for m in modules if ready(before,m) and ready(after,m)]
    missing = sorted(n for n,r in records.items() if r["module"] not in chosen)
    save_json(output/"coverage.json", {"frozen_declarations":catalogue_size, "retained_declarations":len(records),
        "separately_withdrawn_auxiliary_declarations":sorted(retired),
        "modules_with_both_artifacts":chosen, "declarations_awaiting_artifacts":missing})
    if not chosen:
        return
    parts = {"before":[], "after":[]}
    for i in range(0, len(chosen), 20):
        group = chosen[i:i+20]
        names = sorted(n for n,r in records.items() if r["module"] in group)
        for label, source in [("before",before),("after",after)]:
            part = work/f"{label}-{i}.jsonl"
            batch(source,part,group,names)
            parts[label].append(part)
    for label, files in parts.items():
        with (work/f"{label}.jsonl").open("wb") as combined:
            for part in files:
                combined.write(part.read_bytes())
    selected = sorted(set(records)-set(missing))
    save_json(work/"names.json", selected)
    subprocess.run([sys.executable, str(ROOT/"reduction/compare_types.py"),
                    str(work/"before.jsonl"), str(work/"after.jsonl"), str(work/"names.json"),
                    str(output)],check=True)
    print(f"{len(selected)} of {len(records)} retained declarations had artifacts on both sides.",flush=True)

if __name__ == "__main__":
    main()
