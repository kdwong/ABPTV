# Verification of the ABPTV blueprint

This record concerns the initial blueprint contribution. The subsequent
Lean installation and library import check are recorded separately in the
[local environment record](abptv-lean-environment.md).

The contribution contains 24 proposed mathematical entries under
`staged/RepresentationTheory.RealCoveringGroups/`. Every entry has status
`staged`; none asserts mathematical admission, a checked Lean proof, or
agreement with an existing Lean declaration.

The inherited Langlands revision is
`64203c5ffe43d9cb599d3b13b68237fbae150c77`. The project specifies Lean and
mathlib `v4.33.0`; mathlib is fixed at
`db584cd6d46c92f209a44c0f1c829460d327499d`. The system default Lean
`4.20.0-rc5` was the version in use at that stage. The validation described below does not
compile the inherited Lean library or prove the ABPTV statements.

The checks used the public `mdblueprint` source
`gametheoryinlean/mdblueprint` at
`5a0878ca0c0d9e0d3904c4bd134b6613b023b449`, with Python 3.11.9.

| Check | Result |
|---|---|
| Mathematical-entry structure, references, formula syntax, and dependencies | 0 errors; 0 warnings concerning the new ABPTV entries |
| Inherited warning comparison | 21 existing warnings concern proof placeholders in inherited Lean declarations. The uncommitted working tree adds one repository-state warning before the contribution is committed. |
| Lean declaration references in both directions | 113 agreeing references, 69 existing Markdown-only references, 0 Lean-only references, 0 mismatches |
| Existing publication checks | `tests/test_publish_md.py`: 3 passed |
| Existing design checks | 15 inherited findings, all in untouched Lean files; no Lean source file is changed by this contribution |
| Local publication | The static preview was generated directly under the task's temporary directory. No public Pages destination was written. |
| Local browser review | 27 pages were checked: the 24 new mathematical entries, their topic page, the index, and the interactive dependency graph; 0 reported rendering issues. Representative mathematical pages were also visually inspected. |
| Browser verification | System Chrome rendered all 27 selected pages, comprising the 24 ABPTV entries, their topic page, the index, and the interactive dependency graph, with 0 reported formula or rendering issues. Representative intertwining-operator and rank-one example pages were inspected visually. |

The baseline structural and declaration-reference checks were also run on an
unchanged archive of the inherited revision. The baseline had 0 structural
errors, the same 21 proof-placeholder warnings, and the same declaration
reference counts. The new entries therefore introduce no unresolved
reference, dependency cycle, or mathematical-entry warning.

The statements retain their stated external prerequisites. In particular,
the compact-type unitarity detection theorem, the analytic construction and
properties of normalized principal-series intertwining operators, and the
Howe-correspondence results are not replaced by unspecified predicates or
asserted as already proved in Lean. The lattice, rank-one, and Hermitian-form
calculations are distinguished from the representation-theoretic comparison
theorems needed to apply them.

No new Lean declaration was introduced, and no ABPTV Lean proof or `lake build`
is claimed. A complete workshop submission still requires the formal proofs,
the comparison of formal and written statements, checked revisions, and
the recorded axioms of the checked declarations.
