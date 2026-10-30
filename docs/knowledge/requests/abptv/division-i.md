# Division I: Central double covers and the lattice radical

Prove the commutator pairing for an arbitrary central double cover of an abelian group. Identify the image of the center with its radical. Prove the finite genuine central-character theorem, including uniqueness, the square-dimension formula, and the induced-representation decomposition. Prove the even-lattice radical formula and state its specialization to the compact Cartan cover.

Retain the distinction between the finite theorem and the broader Lie-group assertion of ABPTV Proposition 2.2. The latter requires an additional reduction; it is not discharged by a finite-group proof.

Mathematical entries:

- [`unitary_shimura.central_cover_pairing`](https://github.com/kdwong/ABPTV/blob/main/docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/central_cover_pairing.md)
- [`unitary_shimura.finite_central_character`](https://github.com/kdwong/ABPTV/blob/main/docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/finite_central_character.md)
- [`unitary_shimura.lattice_radical`](https://github.com/kdwong/ABPTV/blob/main/docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/lattice_radical.md)

Prerequisite divisions: none; this is an independent starting point.

Acceptance criteria common to every division:

- The written and formal mathematical statements agree in hypotheses, quantifiers, normalization, and conclusion.
- Definitions are given directly; alternative descriptions are comparison theorems.
- A readable mathematical proof accompanies each principal assertion.
- Every linked Lean declaration is checked at a recorded Lean and mathlib revision; its dependencies and `#print axioms` output are recorded.
- No unfinished proof, admitted assertion, or unproved analytic input is presented as a completed unconditional theorem.
- Mathematical entry checks and Lean-to-entry references pass; the alignment review records its actual scope.

Source: Adams--Barbasch--Paul--Trapa--Vogan, *Unitary Shimura correspondences for split real groups*, JAMS 20 (2007), 701-751, https://doi.org/10.1090/S0894-0347-06-00530-3. Exact section and theorem locations are recorded in the linked entries.

Shared foundation: [RealCoveringGroup reuse assessment](https://github.com/kdwong/ABPTV/blob/main/docs/knowledge/reviews/abptv-realcoveringgroup-reuse.md). Begin with the existing `RealCoveringGroup.AlgebraicDoubleCover` and extend it by the commutator pairing; do not repeat its algebraic extension definition. Its present source prescribes Lean 4.24, so compatibility with our prescribed version must be checked before introducing the dependency.
