# ABPTV Lemma 6.3: positive-Cartan image review

Date: 2026-11-12

## Scope

New module: `LanglandsLean.RepresentationTheory.RealCoveringGroups.AssociatedPositiveCartanImage`.

The three public theorems prove that the actual real-point torus homomorphism maps the identity component onto the identity component. The retained and dual cases use their existing `SplitRealRootDatum` realizations and the prescribed associated cocharacter map. Differential surjectivity is derived by the existing associated differential equivalences. It is not an assumption in either specialized theorem.

The proof uses the existing equality between the split-torus exponential image and its identity component. Every target point is an exponential. Lift its tangent vector through the differential and apply exponential naturality. The reverse inclusion follows from continuity.

## Review

- No new mathematical definitions, replacement torus models, or changed theorem signatures.
- Actual scheme real points, their standard topology, and the actual induced homomorphism are retained.
- No `sorry`, custom axiom, or additional analytic hypothesis introduced.
- The home node and three matching Blueprint markers are `unitary_shimura.associated_root_datum_and_cartan_image`; coordinator handles shared node declaration registration.
- Focused normal-kernel compilation passed with no diagnostics and emitted the module olean.
- `python -X utf8 scripts/lint_design.py` reports 16 findings in unrelated existing files, none in this new module. Full log: `tmp/associated-positive-cartan-design-lint.log`.
- Axiom audit: `lean/AssociatedPositiveCartanImageAudit.lean`; output retained in `tmp/associated-positive-cartan-image-axioms.log`.

This does not alone prove Lemma 6.3: compact image and covering-center identification must still be integrated. No full build, publication, aggregate status promotion, or commit was performed by this worker.
Axiom audit completed successfully: all three theorems depend only on propext, Classical.choice and Quot.sound.
