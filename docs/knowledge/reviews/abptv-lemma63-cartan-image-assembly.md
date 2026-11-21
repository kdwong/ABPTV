# ABPTV Lemma 6.3: full Cartan image assembly

Date: 2026-11-12

`AssociatedCartanImageAssembly.lean` proves `range_splitTorusMap_eq_doubleCover_center_image` on the actual real points of two split algebraic tori.

The two explicit image hypotheses are: (1) the square-one subgroup image equals the image of the centre of the restricted double cover, included in the target torus; (2) the source identity-component image equals the target identity component. These are intended to be discharged by the separately proved compact and positive associated-map comparisons. The conclusion is equality of the entire map range with the centre image of the target cover.

Forward inclusion factors an arbitrary source point into its compact and positive factors. The compact hypothesis and the covering-centre factorization put the first image in the centre image; the second is central because positive target points are squares. Reverse inclusion factors a target centre-image point into its compact centre-image and positive components, then lifts each through the corresponding image equality.

## Checks

- Focused ordinary Lean compilation passed with no diagnostics; module olean emitted.
- No new definitions, custom axioms, `sorry`, or changed existing statements.
- Design lint: 16 findings in unrelated files, zero in the assembly module. Log: `tmp/associated-cartan-image-assembly-design-lint.log`.
- Axiom audit source: `lean/AssociatedCartanImageAssemblyAudit.lean`; output: `tmp/associated-cartan-image-assembly-axioms.log`.
- One principal Blueprint marker, existing home `unitary_shimura.associated_root_datum_and_cartan_image`.

This helper does not assert that the remaining original rational/root-data comparison is complete. Full paper-level coverage remains the coordinator's responsibility. No full build, shared catalogue changes, commit or publication by this worker.
Transitive axiom audit passed: only propext, Classical.choice and Quot.sound.
