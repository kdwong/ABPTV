# ABPTV 6.3 compact-image assembly review (2026-11-11)

Scope: `AssociatedCompactCartanImage.lean` only. This is an intermediate proof pass, not publication or a claim of unconditional verification of Lemma 6.3.

## Exact statements

- `range_associatedCompactCartanMap_retained_eq_map_center`: uses the actual retained associated lattice map; odd root-length reciprocals and their normalization imply the even-pairing image. The only covering input is the explicitly stated commutator formula.
- `range_associatedCompactCartanMap_dual_eq_map_center`: uses the actual dual associated lattice map; integral normalization discharges the lattice-image hypothesis.
- `map_center_eq_bot_of_isG2`: derives trivial compact centre image from the retained comparison and the proved vanishing of the G2 compact map.

## Faithfulness

No new definitions, alternative group models, custom axioms, or admitted proofs. Existing associated lattice maps and the integral normalized coroot form are reused. `Multiplicative` only changes notation on the existing lattice quotient. No asserted equivalence with the original compact torus is assumed or silently inferred. The separate original-torus coordinate and commutator bridges remain necessary before claiming Lemma 6.3 in its full original setting.

## Verification

Initial focused `lake env lean` passed for all three declarations. A final transitive-axiom audit is being run separately and will be reported to the coordinating thread. There is a harmless overlapping-instance warning on the G2 specialization (the ambient crystallographic instance and G2 each imply integral valuedness); the declarations retain the same ambient lattice instances.

`lint_design.py` reported 17 pre-existing findings in other files and none in the touched source. This pass has not run a full lake build or shared catalogue/reverse-reference integration, and does not authorize publication. The shared definition ledger records this design. Shared blueprint markers, node declaration lists, root imports, and webpage refresh are reserved for the coordinator's single publication task after the complete coherent proof set is ready.

## Root-length commutator parity

`RootLengthCommutatorParity.lean` contains `zpow_rootLength_mul_eq_ite`. For a group element z of square one and integers with t*n=s*m, it proves z^(t*n) equals z^n when both t and s are odd and equals one otherwise. This is the exact parity conversion needed after the metaplectic criterion and symmetry of the normalized coroot form are identified. Ordinary Lean compilation passed and its transitive axioms are exactly propext, Classical.choice, Quot.sound. The isolated olean has been emitted. It does not itself establish the geometric metaplectic criterion or its compatibility with the rational root system.

Final compact-image audit completed successfully: all three new compact-image declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`. The harmless G2 overlapping-instance warning remains. Root-length parity likewise passed its audit with the same standard axioms. This does not change the explicitly conditional geometric scope above.

## Actual compact-group comparison

`AssociatedCompactCartanCenter.range_eq_map_center_of_lattice_evaluation` passed ordinary Lean and transitive axiom audit (propext, Classical.choice, Quot.sound only). It uses actual group homomorphisms and proves their image equals the projection of the covering centre. The sign-evaluation maps are assumed surjective and compatible here; a separate split-torus theorem instantiates those hypotheses from actual cocharacters. No quotient-coordinate equivalence is assumed. The lattice-image and commutator hypotheses remain explicit. Dedicated oleans for both compact comparison modules have been emitted successfully.

## Original-group comparison still outstanding

The current file `AssociatedOriginalCompactImage.lean` now proves the compact image equality on actual square-one torus subgroups, deriving the sign-coordinate surjectivity and naturality from `SplitTorusCompactCoordinates`. It passed ordinary Lean and emitted an olean; its audit is tracked separately. The lattice-image and normalized commutator identities are still explicit hypotheses.

Inspection of `AlgebraicEndpointParity.lean` and `OriginalMetaplecticRootCriterion.lean` shows that original endpoint conjugation/Cartan integers and the algebraic weight comparison already exist. To use them for the rational root pairing P in Definition 6.1, the remaining comparison must identify its roots with the actual Lie roots, its coroot lattice with the actual cocharacter lattice, preserve endpoint evaluation and Cartan integers, and preserve relative root lengths/type so that metaplectic roots correspond to odd reciprocal lengths. No public theorem providing this complete comparison was located. This is a mathematical formalization gap, not a denied tool action or an invitation to add the desired commutator as an axiom. Lemma 6.3 remains partial until it is discharged.

The `map_compactCartan_eq_map_center_of_lattice` final audit completed successfully with only `propext`, `Classical.choice`, and `Quot.sound`. All four directly authored comparison/parity modules have checked dedicated oleans. The latest design-lint run found 16 unrelated pre-existing findings and no findings in these modules. The reduction in repository-wide count is due to concurrent work elsewhere, not this task. Shared catalogue integration, full lake build, reverse-reference checks, and publication remain unperformed in this isolated proof pass.

## Coherent prerequisite checkpoint

All eight modules in this worker subtree passed ordinary Lean checks and standard-axiom audits, with dedicated oleans emitted: AssociatedCompactCartanImage, RootLengthCommutatorParity, AssociatedCompactCartanCenter, AssociatedOriginalCompactImage, SplitTorusCompactCoordinates, AssociatedPositiveCartanImage, CoveringCartanCenterFactors, and AssociatedCartanImageAssembly. The last theorem `range_splitTorusMap_eq_doubleCover_center_image` derives full image equality from compact equality and positive-component surjectivity. It does not assume any unproved positive centrality or replacement group coordinates. The parent-coordinated separate LatticeCommutatorFromGenerators helper is also available and audited. This is a verified prerequisite checkpoint only: Lemma 6.3 remains partial for the original-group root comparison reason above. No full project build, shared catalogue integration, webpage update, commit, or push was performed by this subtree.
