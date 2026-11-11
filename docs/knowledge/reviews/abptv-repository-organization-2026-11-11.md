# ABPTV repository organization — 11 November 2026

The repository contains the numbered results of the ABPTV paper, their
supporting mathematical entries, and the foundations required by their
statements and proofs. The paper order and all mathematical identifiers are
preserved. Lemmas 4.18–4.20 remain together in Section 4.

## Retained mathematics

The published sources retain 242 ABPTV entries and 144 foundational entries.
The selection includes their transitive prerequisites, every entry associated
with a retained Lean module, and the pointwise and splitting-field comparisons
used in the definitions. All original statements, hypotheses, Lean declarations,
and numbered-result coverage assessments are unchanged. Historical verification
records and the design ledger remain available. Unfinished local mathematical
work is preserved separately from the checked publication, within the same
project.

The necessary algebraic-group and Lie-theoretic sources retain their established
module names. Jia-Jun Ma's `realcoveringgroup` dependency, its revision, and the
external Lie-theory sources and licences are unchanged. See the
[foundation assessment](abptv-realcoveringgroup-reuse.md).

## Removed duplication and unrelated material

- 145 inherited mathematical entries outside the retained scope. Related
  reading links refer to the original inherited revision; no prerequisite
  edge of a retained entry is removed.
- 541 obsolete generated website files. The complete local blueprint is
  generated outside the repository; `progress.html` remains the standalone
  offline report.
- Superseded general Langlands roadmaps, plans, personal editor settings,
  old eight-division request files, and publication to another project's site.
- Six unused import files and four unused examples. No ABPTV proof module
  or required foundational declaration is removed.

The repository history retains earlier versions. Reading instructions are
consolidated in `README.md`, `ABPTV.md`, and `docs/publishing.md`; current
mathematical obligations are recorded in the paper entries and their supporting
catalogues.

## Verification

The ordinary `lake build` includes all **704** published project modules.
It completed successfully with **9,733** jobs. Only the default import file
and the RealCoveringGroups import file changed among retained Lean sources;
all retained mathematical declarations and dependency revisions are unchanged.
All **74** supporting tests passed with the installed mdblueprint compiler.

The design check reports twelve pre-existing findings in untouched foundational
files. This reorganization introduces no finding in a touched Lean file.
Compilation verifies the retained declarations; it does not promote any
conditional, partial, staged, or conjectural paper result to a complete proof.
