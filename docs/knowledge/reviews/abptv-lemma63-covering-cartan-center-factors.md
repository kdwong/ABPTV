# ABPTV Lemma 6.3: covering Cartan centre factors

Date: 2026-11-12

## Mathematical assertion and proof

`CoveringCartanCenterFactors.lean` proves that every square in the abelian base of a central double cover lies in the image of its centre. Bimultiplicativity of the commutator pairing reduces this assertion to the square of a kernel element, which is one by the original double-cover kernel description.

For an abelian group factored as `M P`, where every element of `P` is a square in the ambient group, membership in the centre image is equivalent to a product of an element of the restricted-cover centre image on `M` and an element of `P`. The proof compares the actual restricted commutator pairing with the original pairing using lifts, then uses bimultiplicativity. It does not assume that the positive factor is central.

For actual real points of a split torus, the existing `mem_connectedComponent_one_iff_exists_square` identifies the positive factor with the squares. The existing continuous Cartan factorization produces `M A^0`, with `M` characterized by `x^2=1`. Thus `mem_splitTorus_doubleCover_center_image_iff_factors` supplies the full centre-image product formula without any additional component-centrality or factorization hypotheses. The cover need only be an algebraic central double cover of those real points; this is stronger than the topological case required by the paper.

## Verification and scope

- Full focused ordinary Lean compilation passed, exit 0, no diagnostics; dedicated module olean emitted.
- All four public declarations carry the existing home marker `unitary_shimura.associated_root_datum_and_cartan_image`.
- No new definitions, custom axioms, `sorry`, changed existing signatures, or replacement torus models.
- Design lint: 16 unrelated findings, none in this file. Log: `tmp/covering-cartan-center-factors-design-lint.log`.
- Transitive axiom audit source: `lean/CoveringCartanCenterFactorsAudit.lean`; log: `tmp/covering-cartan-center-factors-axioms.log`.
- The coordinator owns registration in shared catalogues and the final Lemma 6.3 assembly. No aggregate status promotion, full build, commit, or publication is asserted here.
Axiom audit completed successfully: all four public theorems depend only on propext, Classical.choice and Quot.sound.
