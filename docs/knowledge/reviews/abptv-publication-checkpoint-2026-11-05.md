# Publication checkpoint, 5 November 2026

## Scope

The requested publication includes the saved mathematical formalization,
paper-section organization, proof presentation, and offline progress record.
The destination is the existing `codex/abptv-blueprint` branch of
`https://github.com/kdwong/ABPTV.git`.

The completed metaplectic-root and pseudospherical Weyl-invariance assertions
retain their original hypotheses. Their blueprint entry has status `proved`.
Completed entries retain the short Lean proof status; detailed status panels
are omitted from their visible mathematical exposition. Proposed entries
retain their recorded statuses.

## Linking and organization

Five mathematical entries have updated Lean module lists following the saved
separation of large modules:

- `unitary_shimura.root_endpoint_and_weyl_comparisons` includes
  `AlgebraicAdjointTangent`.
- `unitary_shimura.real_points_smooth_closed_embedding` includes
  `RealPointsAtlas`.
- `unitary_shimura.algebraic_imaginary_centralizer` includes
  `AlgebraicRealPointCentralizer`.
- `unitary_shimura.cocharacter_conjugation` includes the seven separated
  cocharacter modules recorded in the source tree.
- `unitary_shimura.highest_weight_spectral_comparison` includes
  `ComplexCartanRootSpaces`.

These metadata changes preserve mathematical identifiers, declared theorem
names, hypotheses, prose, and proof statuses. A lexical comparison of the two
saved cocharacter modules with their replacements found the same 90 explicitly
named definitions, abbreviations, structures, classes, lemmas, and theorems,
with no omitted or additional names. This comparison is an organizational
check; Lean verification remains a separate requirement.

## Review evidence

The pre-commit checklist and applicable design conventions were read. At the
initial review, 537 existing or newly created changed files were inspected.
The inspection found no merge-conflict markers, credential-pattern matches,
compiled artifacts, or duplicate admitted mathematical identifiers.
No `sorry`, `admit`, or `axiom` declarations were found in the
`RealCoveringGroups` directory.

`python -X utf8 scripts/lint_design.py` initially reported 19 findings.
Four findings in newly added files were corrected: a redundant type ascription,
two explicit universe declarations, and a repeated spelling of the Laurent
polynomial algebra. The final review run reported 15 remaining findings.
All 15 diagnostic patterns were individually verified against `HEAD` in
14 existing files. The `Comodule` universe declaration is among these
pre-existing findings, although other portions of that file changed.
The review therefore found no newly introduced design-lint finding.
The linter still exits with status 1 because the 15 existing findings remain;
the review does not describe the linter as clean.

The initial line-count review found that `ComplexSplitCartan` had 1,150
lines. Its root-space assertions now reside in `ComplexCartanRootSpaces`
(740 lines); normalized conjugate root triples and their consequences remain
in `ComplexSplitCartan` (440 lines). The five modules separated during the
preceding revision were also below the 1,000-line limit at this checkpoint.

## Publication checks

All 65 Python checks passed, including preservation of proof-status badges,
separation of individual proofs, and generation of the offline record.
The current publication check reported zero errors and 26 existing warnings.
Reverse references reported 1,543 agreements, 76 Markdown-only references,
five Lean-only references, and zero conflicting references. All 426 published
status badges agree with their individual records. Completed entries retain
their badges and omit their detailed Lean buttons.

The complete publication was refreshed in both local blueprint directories.
The metaplectic-root page was inspected after rendering: its `proved` badge
is visible, the three proofs are independently folded, and no mathematical
rendering errors or horizontal overflow were observed.

The self-contained `progress.html` lists all 157 ABPTV entries: 111 proved,
20 formalized, 25 staged, and one admitted overview. It was opened directly
from disk with networking disabled. Reading without JavaScript, searching,
status and section filtering, and desktop and mobile layouts were checked.
All content, styles, and controls are included in that file. Its statuses
are derived from the mathematical sources when the page is regenerated.

The combined check of the four original pseudospherical declarations reports
only `propext`, `Classical.choice`, and `Quot.sound`.

The combined import check exposed generated local-instance names shared by separately checked modules. The affected instances now have distinct names in three files. Their mathematical types and proof expressions are unchanged.

## Final verification

The fixed mathematical checkpoint captured at 2026-11-05T23:33:49.491499+08:00 passed the complete Lean build on 2026-11-06T00:54:12+08:00 (9,309 tasks). All 1,089 recorded mathematical source hashes agree with the checked inputs. The corrections from the preceding passes are included; no new mathematical hypothesis was introduced.

The publication was regenerated from these fixed sources. Its knowledge check reports zero errors and 26 existing warnings; reverse references report 1,543 agreements and zero conflicting references. All modules meet the 1,000-line limit. The 15 pre-existing design-lint findings remain separately recorded above.

Subsequent working changes from the other running proof task are preserved outside this fixed publication checkpoint.

GitHub publication succeeded on 2026-11-06T00:54:21+08:00: checkpoint `bcd4a1a72340472c0032690c54c6d62afce7c544` on `codex/abptv-blueprint`.
