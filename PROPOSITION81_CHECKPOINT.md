# Proposition 8.1 saved progress

The compact sources were merged into the main ABPTV project on 12 December 2026. The figures and process identifiers below describe the 2 December checkpoint. Attempt 15 ended on 3 December with errors in the covering proof of (8.2)(b) and the linear proof of (8.3)(b). The saved archive contains the resumption materials for that revision. The merged sources await Lean verification. [Build log](.compact-work/logs/prop81-round-1-full-build-15.log) · [Exit record](.compact-work/logs/prop81-round-1-full-build-15.json).

Saved 2026-12-02T20:57:40+08:00 in `C:\Users\kayue\Desktop\ABPTV-compact-experiment` on `experiment/lean-70pct-reduction`.

The fixed scope has decreased from **32,229 to 16,113 physical lines**, a reduction of **16,116 lines (50.005%)**. The historical proposition-specific scope has decreased from 33,721 to 16,113 lines. The whole project has decreased from 430,082 to 398,225 lines, a reduction of 31,857 lines. These counts concern overlapping populations and must not be added.

The saved source signature is `5c2febf6dc13a74165e272b22b8a133c3188467716c62771f3f93d2207f3ad50`, covering 2469 Lean and package configuration files. All current sources are saved in the [dated archive](.compact-work/checkpoints/prop81-20261202-205740/progress.zip), together with the reports, verification evidence, uncommitted changes and resumption scripts. The adjacent `state.json`, `source-manifest.json` and `archive-sha256.txt` identify the saved state. Compiler products are not included in this source archive.

## Verification at the saved observation

**59 of 64 proposition-specific modules have current compiled outputs. Five remain**

- `OriginalAlgebraicDominantComparison`
- `OriginalAlgebraicLeviEquation82b`
- `OriginalAlgebraicLeviNormalization`
- `OriginalAlgebraicLinearLeviEquation83b`
- `OriginalProposition81`

The ordinary full verification is attempt 15, session `11046`, native Lake process `18340`. The observed linear proof worker is `5508`. The post-build comparison follower is session `76946`. The complete reduction is not yet verified.

The latest source audit preserves the written statements of all 122 numbered witnesses, the same 19 existing proof obligations, all 39 numbered definitions and abbreviations, and all 54 published spherical FPP sources. The full current theorem comparison and axiom audit remain pending.

## Resumption instructions recorded on 2 December 2026

Inspect `.compact-work/logs/prop81-round-1-full-build-15.log` and its terminal `.json` and `-sources.json` receipts. Confirm the actual native process before starting another check. Retain the existing verification while it is live. An observation timeout does not terminate Lean.

After a stable successful full verification, `.compact-work/prop81_follow_verified_build.py 15` runs `.compact-work/prop81_verify_after_full.py 15`. The latter compares the two principal statements and six supporting definitions with the frozen historical reference and checks both principal transitive axiom sets. If the follower has already returned, inspect its actual results before repeating a check.

After a genuine failure, inspect the reported error before applying a repair. The batch-only proof-information alternatives and the dependent factor-map alternative are staged in `.compact-work/prop81-round1-levi-chart-candidate-hashes.json`. Their complete proofs have not been accepted. Do not install them solely on the strength of a focused check.

Detailed history is in `.compact-work/prop81-round1-current-resume.md`. The mathematical reductions and line populations are described in [the proposition report](reduction/proposition81.md). No commit or push was made. The original repository was not changed. The running verification was not interrupted to save this checkpoint.
