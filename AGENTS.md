# Working on ABPTV

This is one project formalizing the numbered results of the ABPTV paper.
Read `README.md`, `ABPTV.md`, and `docs/01-design-conventions.md` before
changing its organization. Keep all paper sections in the same project;
Lemmas 4.18–4.20 belong together under Section 4.

## Mathematical sources and status

- `docs/knowledge/paper/01.md`–`14.md` follow the paper. Each numbered entry
  gives its statement, a mathematical proof or an explicit remaining
  assertion, and the Lean declarations verifying the indicated steps.
- `docs/knowledge/paper/status.json` records the coverage of those numbered
  entries. A proved prerequisite, conditional comparison, or special case
  does not establish the entire paper theorem. A formalized definition
  does not assert existence. Preserve exact hypotheses and categories.
- `docs/knowledge/nodes/` and `staged/` contain supporting mathematical
  entries. Their catalogues and prerequisites belong to the same blueprint.
  Shared foundations remain in their natural mathematical topics.
- `docs/knowledge/reviews/` retains mathematical and verification evidence.
  Historical reports do not override current declarations or later corrections.

Use mdblueprint, the existing Markdown/YAML format, KaTeX mathematics, and
`[[node:id|label]]` references. Do not introduce a separate LaTeX/plasTeX
blueprint. Preserve existing node identifiers, Lean module names, and source
locations used by active mathematical work. Do not rename the historical
`LanglandsLean` library merely to change the project title.

## Definitions and proofs

1. Write the standard mathematical definition before its Lean declaration.
   Transcribe that definition using the existing mathematical objects.
   Equivalent descriptions require proved comparison theorems; they do not
   replace the definition. In particular, characters and cocharacters are
   homomorphisms of algebraic groups, with opposite arrow directions.
2. Reuse existing names and categorical morphisms. Do not introduce a
   second definition, an encoded replacement, or an existential over an
   unprovided mathematical structure for convenience.
3. Keep definitions in their mathematical topics. `Examples/` is reserved
   for illustrations. Correct an erroneous definition in place rather than
   retaining incompatible meanings of the same concept.
4. Follow the naming, conversion, size, and placement requirements in
   `docs/01-design-conventions.md`. Give principal declarations matching
   `Blueprint:` markers at the beginning of a docstring line. A declaration
   cited by a mathematical entry must establish that entry's exact assertion.
5. Distinguish assumptions, constructions, and conclusions. Do not weaken
   a paper statement to obtain a proof or infer mathematical completeness
   from successful compilation or a rendered page.

## Working order

1. Record a new or contested design in `docs/04-design-ledger.md` before
   changing it. State the mathematical definition, Lean form, comparison
   theorem, and names. Show a new design to the owner; existing explicit
   authorization applies. Amend the ledger first when correcting a design.
2. Work in small, mathematically coherent units. Inspect active work and
   preserve other tasks' edits. Do not stop their processes or run competing
   builds using the same output directory.
3. Use focused Lean checks while proving individual results. Before a commit
   touching mathematical entries or Lean, require a complete `lake build`,
   zero knowledge-check errors, and zero reverse-reference cross-mismatches.
4. Run `python -X utf8 scripts/lint_design.py`; new findings in touched
   files block publication. Walk `docs/03-review-checklist.md` and record the
   review outcome, including pre-existing findings, in the commit message.
5. Refresh the progress report and blueprint after a coherent set of
   changes. Use one publication task for shared catalogues. Preserve the
   distinction between published proofs and unfinished local work.

The default Lean root is `lean/LanglandsLean.lean`; it must include every
published project module through its imports. Do not create separate
publication targets for individual paper theorems.

## Tools and references

- Workflow: `docs/02-agent-workflow.md`.
- Local blueprint and publication checks: `docs/publishing.md` and
  `scripts/refresh_blueprint.py`; this script does not compile Lean.
- Mathematical review prompt: `docs/design/review-prompt.md`.
- Source provenance and shared definitions:
  `docs/knowledge/reviews/abptv-realcoveringgroup-reuse.md` and
  `lean/vendor/lie-integration/SOURCE-PINS.json`.

The local mdblueprint checkout is normally `../tmp/mdblueprint`; its Python
interpreter is `.venv/Scripts/python.exe` on Windows. Use explicit paths
when working in another checkout. Run `tools.knowledge.check` and
`tools.knowledge.lean_reverse_check` from that checkout, with the absolute
path to this repository's `docs/knowledge`.

For Lean proof passes, use the installed workflow at
`../tmp/lean4-skills/plugins/lean4/skills/lean4/SKILL.md`. Preserve theorem
statements and use file-level Lean diagnostics or `lake env lean <file>`
when Lean language-server tools are unavailable. Do not use a Lean Blueprint
skill to replace mdblueprint. Do not remove or overwrite unfinished local
mathematical work during repository maintenance.
