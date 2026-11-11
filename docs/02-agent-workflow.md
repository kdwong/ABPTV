# Agent workflow

Use four steps: **Identify → Blueprint → Formalize → Link**. The unit of
work is one mathematical assertion, or a closely related group of assertions
needed for the same conclusion. The design requirements are in
[the conventions](01-design-conventions.md); the requirements before a commit
are in [the review checklist](03-review-checklist.md).

## 1. Identify the next mathematical obligation

Read the current statement and its immediate prerequisites. Record the exact
conclusion, hypotheses, existing declarations to reuse, and the missing
assertion. Prefer an assertion that permits application of an established
theorem to the original groups. A further conditional formulation is useful
only if it proves a missing implication needed by that application.

Search the project before Mathlib. Use `lean_local_search`, `lean_leansearch`,
or `lean_loogle` when available; otherwise use `rg` against the relevant
project and Mathlib files. Record the useful declaration names with the
current proof notes. Reuse a recent survey while its relevant sources remain
unchanged; a new survey document is unnecessary for every lemma.

Inspect current changes and active work before editing. Assign disjoint source
files to simultaneous tasks. Before saving, compare the file with the version
read at the start; preserve intervening changes. Do not overwrite another
task's edits, terminate its processes, or start a second build writing to its
output directory. An independent investigation may continue in its own
temporary directory. If independent work is unavailable, wait for the shared
prerequisite rather than duplicate its proof.

## 2. State the result and organize the proof

Amend an existing mdblueprint entry when it already states the required
result. Keep its id, mathematical hypotheses, and canonical source location.
New or contested definitions follow the design ledger procedure in `AGENTS.md`.

For a new entry, follow the neighbouring entries and the mdblueprint node
format. Include the required frontmatter, exact statement, direct `uses:`
references, and a mathematical proof or an explicitly identified outstanding
argument. Retain `\(...\)` and `\[...\]` delimiters. Keep proposed assertions
under `staged/` until the admission requirements are met. Do not give an
unproved assertion a Lean witness merely because a related special case exists.

A result page should have one principal statement and its proof. Give each
substantive auxiliary assertion its own labelled statement and proof before
using it. Reuse an existing result by reference, explaining how its hypotheses
hold. Extract an auxiliary assertion to a separate entry when it is needed
elsewhere or obscures the principal proof. Do not create an entry for each
immediate inference. Keep a full justification of every substantive step;
shortening a proof must not turn an unproved assertion into an implicit
assumption.

Use `uses:` for direct mathematical dependencies. Reading order and lists of
supporting results belong in the section catalogue. A proof overview links to
the constituent theorems; it does not reproduce their proofs or count as an
additional theorem to prove.

## 3. Formalize and check the chosen assertion

Use the installed proof skill at
`../tmp/lean4-skills/plugins/lean4/skills/lean4/SKILL.md` for proof passes.
The former `lean-sorry-crusher` requirement is superseded by that installed
workflow. Preserve the theorem statement throughout the proof pass. Establish
necessary identifications as theorems; do not alter the underlying definitions
to make the proof easier.

Use file-level diagnostics after a focused edit. When available, inspect goals,
types, and candidate tactics through Lean LSP. Otherwise use `lake env lean
<file>` from `lean/`, with the required dependencies already compiled. If a
dependency is absent or has changed, compile only the necessary modules once,
then resume file-level checks. Do not run a whole-project build to discover
local proof errors. Do not repeat a successful check unless its relevant source
or dependencies have changed.

Before recording a theorem as proved, verify all of the following:

- The declaration has the original quantified statement, including every
  construction, comparison, normalization, and uniqueness assertion.
- Each additional hypothesis of an intermediate theorem is either part of the
  original statement or has been proved for the original objects.
- Lean accepts the final declaration, and its axiom report contains neither
  `sorryAx` nor an unapproved custom axiom.
- The mathematical proof and the Lean declaration agree in scope.

A conditional theorem may be complete under its own stated hypotheses while
the original theorem remains outstanding. A formalized definition does not
establish existence. Counts of lemmas, lines, or successful checks do not
measure completion of the principal result.

## 4. Link and record the completed result

Update `lean.modules`, `lean.declarations`, and declaration-level `Blueprint:`
references together. Mark `verification.alignment: aligned` only after
comparing the actual statements. Record the exact verified scope and any
remaining assertion in the relevant result entry. Keep execution details and
check output in a verification record, rather than in the mathematical proof.

Run knowledge and reverse-reference checks once for the coherent set of
changes. Inspect new warnings as well as errors. Regenerate and inspect the
affected mathematical pages after the source changes are complete. Assign one
task to update shared catalogues and the preview; parallel proof tasks should
not each regenerate them. Keep an existing preview available until a complete
replacement has passed its checks.

At a completed proof or publication checkpoint, append the dated progress to
`docs/progress.json` and regenerate the self-contained offline record with
`../tmp/mdblueprint/.venv/Scripts/python.exe scripts/update_progress.py` from
the repository root. Keep its short proof statuses derived from the
mathematical entries. Record verification and GitHub publication as completed
only after those actions succeed.

The following distinction governs verification:

| Change | Required verification during ordinary work |
|---|---|
| Prose or catalogue only | Mathematical review, knowledge check, and inspection of the affected rendered pages; reverse-reference check if links changed |
| One Lean proof | File-level Lean check and the axiom report for the completed result; check affected references |
| Imports or shared declarations | Required dependency modules and affected direct dependents, followed by the same statement and axiom checks |
| Commit, release, or requested whole-project checkpoint | Design lint, review checklist, knowledge and reverse-reference checks, full Lean build, and publication checks required by the project conventions |

The full-build requirement before a commit does not require a full build after
each local edit. A successful publication does not establish that Lean builds:
`scripts/publish_md.py` checks knowledge and reverse references, but does not
run `lake build`.

GitHub issues, comments, commits, and remote publication are separate actions.
Use existing issues when relevant; do not create or close an issue for every
helper lemma. Perform external actions only within the user's authorized
scope. Local proof work does not require an issue, a commit, or a remote
publication before the next assertion can be considered.

## Priorities in Sections 4 and 5

Read the current [Section 4 catalogue](knowledge/nodes/RepresentationTheory.RealCoveringGroups/04_pseudospherical_principal_series/topics.md)
and [Section 5 catalogue](knowledge/nodes/RepresentationTheory.RealCoveringGroups/05_pseudospherical_representations/topics.md)
before selecting work. These sources govern the current statuses; the table
below specifies how to choose subsequent work, not an independent status record.

| Principal assertion | Reuse and next obligation |
|---|---|
| Section 4 root rotations | Reuse Theorems I–IV and their proved comparisons. Investigate them again only for a concrete error or an unmet hypothesis in a subsequent application. The proof overview is not a further construction theorem. |
| Proposition 5.2 | Start from the existing extension theorem on the original split Cartan. Discharge its remaining hypotheses from the original algebraic group assumptions: the prescribed Borel and Cartan comparisons, and the required simplicity of the real Lie algebra. Follow the precise remaining assertions in `pseudospherical_extension`. |
| Distinguished constituent | Apply the established compact realization, multiplicity-one, and distinguished-subquotient results after constructing the original Iwasawa factors and component homomorphisms. The existing subquotient result allows an ambient module of arbitrary length; finite length remains necessary where a composition series is asserted. Keep finite generation and the Langlands characterization as separate obligations. |
| Exceptional central characters | Apply the existing parity and character-counting results after proving the identifications of the original center, endpoint subgroup, and compact normalizer action. Do not repeat the abstract counting argument. |

At the end of a proof session, state which original hypothesis has been
discharged, which original conclusion now follows, and the next exact
mathematical assertion. If work yields only an auxiliary result, identify the
application that requires it and the hypotheses still to be established.
