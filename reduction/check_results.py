"""Record exact exit codes and the scope of checks performed inside this independent clone."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
from inventory import ROOT, save_json

CHECKS = {
    "baseline_default_build":"prop81-immutable-full-recovered",
    "baseline_python":"baseline-tests-final", "experimental_python":"prop81-finite-tensor-text-tests",
    "baseline_lint":"baseline-lint", "experimental_lint":"prop81-determinant-design",
    "baseline_knowledge":"baseline-knowledge", "experimental_knowledge":"prop81-finite-tensor-text-knowledge",
    "baseline_reverse_references":"baseline-reverse", "experimental_reverse_references":"prop81-finite-tensor-text-reverse",
    "baseline_principal_sources":"principal-immutable-retry", "experimental_principal_sources":"principal-reconstructed",
    "differentiability_structures":"regularity-certificates", "real_point_structures":"real-group-agreement-scope",
    "real_point_application_modules":"real-group-module-sample", "differentiation_and_integral_curves":"foundations-integral-differential",
    "published_section_8_tactic_without_file_operations":"section8-source-step",
    "archived_section_8_identity_environment":"reference-section8-identity",
    "verified_compact_semisimplicity":"semisimple-compact-lifting-and-constituent",
    "verified_original_compact_constituent_source":"semisimple-distinguished-exact-source",
    "verified_rank_one_moments_with_documentation":"rank-one-restored-comments-final",
    "algebraic_theta_theorem_14_2":"algebraic-theta-paper",
    "algebraic_action_generators":"algebraic-joint-generators-conversion-hc",
}

def compact_builds(directory):
    """Identify the latest ordinary build and the one that checked the present sources."""
    source_root = ROOT / "lean"
    digest = hashlib.sha256()
    for path in sorted((source_root / "LanglandsLean").rglob("*.lean")):
        digest.update(path.relative_to(source_root).as_posix().encode())
        digest.update(path.read_bytes())
    current = digest.hexdigest()
    runs = []
    for log in directory.glob("reconstructed-current-full-*.log"):
        match = re.fullmatch(r"reconstructed-current-full-(\d+)", log.stem)
        if match:
            runs.append((int(match[1]), log.stem))
    latest = max(runs)[1] if runs else None
    for _, tag in sorted(runs, reverse=True):
        receipt = directory / (tag + "-sources.json")
        if not receipt.exists():
            continue
        check = json.loads(receipt.read_text(encoding="utf8"))
        if check["exit_code"] == 0 and check["sources_stable"] and check["before"] == check["after"] == current:
            return latest, tag, current
    return latest, None, current

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("logs",type=Path)
    args=parser.parse_args()
    directory=args.logs.resolve()
    records={}
    latest, verified, digest = compact_builds(directory)
    checks = dict(CHECKS)
    for label, suffix in (("experimental_python", "tests"), ("experimental_lint", "design"),
                          ("experimental_knowledge", "knowledge"), ("experimental_reverse_references", "reverse")):
        for revision in ("prop81-existing-tensor-notation-", "prop81-complete-section-", "prop81-common-filtration-"):
            tag = revision + suffix
            if (directory / (tag + ".log")).is_file():
                checks[label] = tag
    if latest:
        checks["experimental_default_build"] = latest
    if verified:
        checks["full_build_of_final_sources"] = verified
    for label,base in checks.items():
        log=directory/(base+".log")
        receipt=log.with_suffix(".json")
        if not log.exists():
            records[label]={"status":"awaiting execution"}
            continue
        if not receipt.exists():
            records[label]={"status":"running","log":log.name}
            diagnostics=[line for line in log.read_text(encoding="utf8",errors="replace").splitlines()
                         if "bad_alloc" in line or "out of memory" in line.lower()]
            if diagnostics: records[label]["observed_errors"]=diagnostics
            continue
        record=json.loads(receipt.read_text(encoding="utf8"))
        content=log.read_bytes()
        records[label]={"status":"completed","log":log.name,"exit_code":record["exit_code"],"started":record["started"],
                        "ended":record["ended"],"log_sha256":hashlib.sha256(content).hexdigest()}
        if any(s in label for s in ("python","knowledge","reverse_references")):
            lines=[l for l in content.decode("utf-8",errors="replace").splitlines() if l.strip()]
            records[label]["summary"]=lines[-1] if lines else ""
    if not verified:
        records["full_build_of_final_sources"] = {"status": "pending", "latest_attempt": latest}
    records["full_build_of_final_sources"]["mathematical_source_sha256"] = digest
    def lint(n):
        return Counter(re.sub(r":\d+: \[",": [",s).replace("\\","/") for s in (directory/(n+".log")).read_text(encoding="utf8").splitlines() if re.search(r":\d+: \[",s))
    if records["baseline_lint"]["status"]==records["experimental_lint"]["status"]=="completed":
        a,b=lint(checks["baseline_lint"]),lint(checks["experimental_lint"])
        records["design_findings"]={"original":sum(a.values()),"experimental":sum(b.values()),"added":dict(b-a),"removed":dict(a-b)}
    records["superseded_default_builds"]={
        "baseline-build":"The evolving source tree changed during the initial warm-up. The immutable baseline build supersedes it.",
        "reconstructed-build":"The experimental build was restarted when the two real-point modules were introduced into its import graph."}
    earlier = directory / "reconstructed-current-full-4-sources.json"
    if earlier.is_file():
        check = json.loads(earlier.read_text(encoding="utf8"))
        if check["exit_code"] != 0 and not check["sources_stable"]:
            records["superseded_default_builds"]["reconstructed-current-full-4"] = (
                "This run reported a timeout in the earlier class-action proof. "
                "The revised proof passed its complete module check. The obsolete run was stopped for verification of the revised edition.")
    save_json(ROOT/"reduction/verification/checks.json",records)

if __name__=="__main__":
    main()
