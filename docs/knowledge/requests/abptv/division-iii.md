# Division III: Pseudospherical compact types and distinguished factors

Define the Lie-group cover, genuine representation, Harish-Chandra module, and normalized smooth principal series in their usual mathematical forms. Construct the associated linear root datum and prove the coroot comparison, with explicit type G2 convention. Prove existence and uniqueness of the pseudospherical compact extension and of the distinguished irreducible composition factor.

Construct the action of the Weyl group on Hom_M(V_mu,V_mu0), prove independence of the lift from the normalizer, and compare any opposite Hom convention by an explicit duality. Preserve the distinctions among full Cartan, identity component, and compact Cartan.

Mathematical entries:

- [`unitary_shimura.notation`](https://github.com/kdwong/ABPTV/blob/main/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/01_introduction/notation.md)
- [`unitary_shimura.pseudospherical_types`](https://github.com/kdwong/ABPTV/blob/main/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/04_pseudospherical_principal_series/06_compact_types/pseudospherical_types.md)
- [`unitary_shimura.distinguished_factor`](https://github.com/kdwong/ABPTV/blob/main/docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/05_pseudospherical_representations/distinguished_factor.md)
- [`unitary_shimura.associated_linear_group`](https://github.com/kdwong/ABPTV/blob/main/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/06_associated_linear_group/associated_linear_group.md)
- [`unitary_shimura.multiplicity_weyl_action`](https://github.com/kdwong/ABPTV/blob/main/docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/10_weyl_actions/multiplicity_weyl_action.md)

Prerequisite divisions: I.

Acceptance criteria common to every division:

- The written and formal mathematical statements agree in hypotheses, quantifiers, normalization, and conclusion.
- Definitions are given directly; alternative descriptions are comparison theorems.
- A readable mathematical proof accompanies each principal assertion.
- Every linked Lean declaration is checked at a recorded Lean and mathlib revision; its dependencies and `#print axioms` output are recorded.
- No unfinished proof, admitted assertion, or unproved analytic input is presented as a completed unconditional theorem.
- Mathematical entry checks and Lean-to-entry references pass; the alignment review records its actual scope.

Source: Adams--Barbasch--Paul--Trapa--Vogan, *Unitary Shimura correspondences for split real groups*, JAMS 20 (2007), 701-751, https://doi.org/10.1090/S0894-0347-06-00530-3. Exact section and theorem locations are recorded in the linked entries.

Blocked by #1

Shared foundation: [RealCoveringGroup reuse assessment](https://github.com/kdwong/ABPTV/blob/main/docs/knowledge/reviews/abptv-realcoveringgroup-reuse.md). Reuse the existing algebraic extension and `IsGenuine` predicate after the common-version check. The topological/Lie cover and the Harish-Chandra definitions there are planned. Compare the full/connected Cartan notation, the actual covered compact group, and the standard-submodule convention before identifying their objects with the ABPTV objects.
