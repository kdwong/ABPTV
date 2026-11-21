---
id: unitary_shimura.type_c_double_edge_rotations
title: The compact symplectic rotations at a double edge
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.symplectic_coordinate_rotations
- unitary_shimura.symplectic_orthogonal_complex_action
- unitary_shimura.symplectic_compact_cartan
- unitary_shimura.linear_petite_double_edge
- unitary_shimura.type_c_prescribed_root_rotations
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 10.9, p. 729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticShortRootRotations
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCDoubleEdgeMatrix
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCDoubleEdgeConjugacy
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCCompactMatrixDifferential
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCDoubleEdgeRotations
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCDoubleEdgeExponential
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCPrescribedRankTwo
  declarations:
  - Langlands.RealCoveringGroups.symplecticPlaneRotation_quarter_interchanges_coordinateRotations
  - Langlands.RealCoveringGroups.symplecticPlaneRotation_opposite_coordinateRotations
  - Langlands.RealCoveringGroups.symplecticPlaneRotation_mem_orthogonalGroup
  - Langlands.RealCoveringGroups.typeC_compactDoubleEdge_matrix_brackets
  - Langlands.RealCoveringGroups.typeC_compactDoubleEdge_curve_conjugacies
  - Langlands.RealCoveringGroups.exists_typeC_compactMatrixLieDifferential
  - Langlands.RealCoveringGroups.typeC_tangent_eq_of_curve_matrix_exp
  - Langlands.RealCoveringGroups.symplecticCoordinateRotation_period
  - Langlands.RealCoveringGroups.typeC_shortDifferenceRotation_two_pi
  - Langlands.RealCoveringGroups.eq_zero_of_typeC_compactDoubleEdge_quarterRotations_neg
  - Langlands.RealCoveringGroups.eq_zero_of_typeC_compactDoubleEdge_oriented_quarterRotations_neg
  - Langlands.RealCoveringGroups.eq_zero_of_typeC_compactDoubleEdge_exp_quarterRotations_neg
  - Langlands.RealCoveringGroups.eq_zero_of_typeC_prescribedDoubleEdge_quarterRotations_neg
  - Langlands.RealCoveringGroups.eq_zero_of_typeC_prescribedDoubleEdge_quarterRotations_neg_of_matrix_exponential
verification:
  alignment: pending
---

# The compact symplectic rotations at a double edge

**Proposition.** In two symplectic coordinates, the real quarter-turn interchanges the coordinate phase rotations, and their opposite-angle product is conjugate to the real plane rotation. The real plane rotation is orthogonal. Both conjugacy identities extend to the compact symplectic group on the full coordinate set. For the matrix generators extended by zero, the two long generators commute, their sum commutes with the short generator, and the long generator acts twice by bracket on the short generator as minus the identity.

**Proof.** The real quarter-turn interchanges the coordinate projections. The opposite-angle comparison follows from the two-coordinate intertwining identity. The orthogonality and bracket assertions follow from multiplication of the two-coordinate real blocks. $\square$

**Proposition.** If the real entries of the compact symplectic matrix subgroup are smooth, its matrix Lie differential is injective and differentiates the matrix entries along every smooth curve through the identity.

**Proof.** The faithful group homomorphism to the units of the real matrix algebra is smooth by entrywise smoothness. Its differential is injective by the finite-kernel differential theorem. The chain rule identifies the derivative along a curve with this Lie differential. $\square$

**Theorem.** Let $i\ne j$ be symplectic coordinate indices, and suppose the real entries of the compact symplectic matrix subgroup are smooth. Let $\alpha$ and $\beta$ be smooth one-parameter subgroups given by the standard normalized matrix exponentials for $e_i-e_j$ and $2e_i$, respectively, in either orientation of each parameter. If the imaginary differentials of $\alpha$ and $\beta$ in a smooth finite-dimensional complex representation have eigenvalues of absolute value at most two, their quarter rotations have no common nonzero vector on which both act by $-1$.

**Proof.** First take the real plane rotation and the first coordinate phase rotation with their standard orientations. Conjugation by the real quarter-turn gives the second coordinate phase rotation. Differentiation identifies the generators with the matrices in the first proposition. Its bracket identities lift by injectivity of the matrix Lie differential. The three rotations therefore satisfy the conjugacy and bracket hypotheses of the compact double-edge exclusion. The two given curves have period $2\pi$ by their block formulas. Reversal multiplies the differential by $-1$ and inverts the quarter rotation, so it preserves the spectral bound and the negative eigenspace. The standard matrix exponential identities identify the two normalized exponentials with these curves after independent choices of orientation. $\square$

**Corollary.** Suppose a split real Lie group and its Lie algebra are identified with the real symplectic group and its Lie algebra compatibly with exponentiation. Assume that the split Cartan subalgebra maps into the diagonal subalgebra, and that the projections of the prescribed normalized root curves into the compact symplectic matrix subgroup are smooth. Under the smoothness hypothesis on the real entries, the projected quarter rotations for any prescribed roots with coordinate functionals $e_i-e_j$ and $2e_i$ have no common nonzero negative eigenvector in any smooth finite-dimensional complex representation of level at most two along the projected family.

**Proof.** The comparison at specified root positions expresses the two projections as the standard matrix exponentials, up to reversal of their parameters. The projections retain the one-parameter subgroup laws. The level bound supplies the two spectral bounds in the theorem, which therefore applies. $\square$
