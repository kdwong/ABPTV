# Division II: Rank-one Weyl operators and the parameter comparison

Prove the eigenspace formula for a unitary involution, including the exact domain and semidefiniteness interval. Define the ordered product with a specified reduced expression and prove equality of corresponding products under a Weyl-equivariant map with the stated coroot scaling. Take the comparison map and its properties as explicit hypotheses until Division III supplies the group-theoretic construction.

Do not assume that a product of positive operators is positive. Do not assert independence of reduced expressions without a proof. Include the metaplectic rank-one endpoint calculation.

Mathematical entries:

- [`unitary_shimura.rank_one_weyl_operator`](https://github.com/kdwong/ABPTV/blob/main/docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/13_intertwining_operators/01_weyl_operators/rank_one_weyl_operator.md)
- [`unitary_shimura.weyl_operator_comparison`](https://github.com/kdwong/ABPTV/blob/main/docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/13_intertwining_operators/01_weyl_operators/weyl_operator_comparison.md)
- [`unitary_shimura.rank_one_example`](https://github.com/kdwong/ABPTV/blob/main/docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/13_intertwining_operators/01_weyl_operators/rank_one_example.md)

Prerequisite divisions: none; this is an independent starting point.

Acceptance criteria common to every division:

- The written and formal mathematical statements agree in hypotheses, quantifiers, normalization, and conclusion.
- Definitions are given directly; alternative descriptions are comparison theorems.
- A readable mathematical proof accompanies each principal assertion.
- Every linked Lean declaration is checked at a recorded Lean and mathlib revision; its dependencies and `#print axioms` output are recorded.
- No unfinished proof, admitted assertion, or unproved analytic input is presented as a completed unconditional theorem.
- Mathematical entry checks and Lean-to-entry references pass; the alignment review records its actual scope.

Source: Adams--Barbasch--Paul--Trapa--Vogan, *Unitary Shimura correspondences for split real groups*, JAMS 20 (2007), 701-751, https://doi.org/10.1090/S0894-0347-06-00530-3. Exact section and theorem locations are recorded in the linked entries.
