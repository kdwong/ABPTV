---
id: unitary_shimura.type_c_mixed_exterior_tensor
title: The inflated two-row classes in the compact symplectic group
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_c_compact_normalizer
- unitary_shimura.type_c_compact_root_weights
- unitary_shimura.type_c_exterior_tensor_diagonal
- unitary_shimura.exterior_tensor_smooth
- unitary_shimura.exterior_tensor_rotation_level
- unitary_shimura.two_row_polytabloids
- unitary_shimura.spherical_petite_realization
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 10.9, p. 729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorPowerContraction
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCCompactMatrixDifferential
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCMixedExteriorTensor
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCTwoRowPetiteRealization
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCMixedExteriorHighestWeight
  declarations:
  - Langlands.RealCoveringGroups.exteriorPowerFirstFactor
  - Langlands.RealCoveringGroups.exteriorPowerFirstFactor_ιMulti
  - Langlands.RealCoveringGroups.exteriorPowerContraction
  - Langlands.RealCoveringGroups.exteriorPowerContraction_ιMulti_tmul
  - Langlands.RealCoveringGroups.exteriorPowerContraction_comp_map
  - Langlands.RealCoveringGroups.typeCConjugateComplexMatrix_inv
  - Langlands.RealCoveringGroups.typeC_mixedExteriorTensorContraction
  - Langlands.RealCoveringGroups.typeC_mixedExteriorTensorContraction_eq_zero_iff
  - Langlands.RealCoveringGroups.exteriorTensorDiagonal_mixedExteriorTensorContraction_basis
  - Langlands.RealCoveringGroups.exteriorTensorDiagonal_mixedExteriorTensorContraction
  - Langlands.RealCoveringGroups.symplecticCompactMixedExteriorTensorRepresentation
  - Langlands.RealCoveringGroups.exists_smooth_level_two_symplecticCompactMixedExteriorTensor
  - Langlands.RealCoveringGroups.isSmoothFiniteRepresentation_typeC_mixedExteriorTensor
  - Langlands.RealCoveringGroups.typeCCompactMixedExteriorTensorFixedEquiv
  - Langlands.RealCoveringGroups.typeCCompactMixedContractionKernelFixedEquiv
  - Langlands.RealCoveringGroups.typeCCompactMixedContractionKernelSphericalEquiv
  - Langlands.RealCoveringGroups.typeCCompactMixedContractionKernelSpherical_irreducible
  - Langlands.RealCoveringGroups.typeC_mixedExteriorTensor_apply_phase_basis
  - Langlands.RealCoveringGroups.typeC_mixedExteriorTensor_basis_mem_contractionKer
  - Langlands.RealCoveringGroups.typeC_mixedExteriorTensor_differential_phase_basis
  - Langlands.RealCoveringGroups.typeC_mixedExteriorTensor_phaseWeight_mem_span
  - Langlands.RealCoveringGroups.exists_typeC_mixedExterior_highestWeight_basis
  - Langlands.RealCoveringGroups.exists_typeC_mixedExterior_highestWeight_line
  - Langlands.RealCoveringGroups.exists_typeC_irreducible_mixedExteriorSubmodule_of_phaseLine
  - Langlands.RealCoveringGroups.exists_typeC_twoRow_mixedExteriorTensor_embedding
  - Langlands.RealCoveringGroups.twoRowDeletionWeylType_mem_typeCSphericalPetiteWeylConstituents
verification:
  alignment: pending
---

# The inflated two-row classes in the compact symplectic group

Let $K=\operatorname{Sp}(2n,\mathbb R)\cap\operatorname O(2n)$.
Write $V=\mathbb C^n$ for its defining complex action and $\overline V$
for the action with entrywise conjugate matrices in the coordinate
basis. For each degree $j$ the mixed exterior tensor is
$\bigwedge^j V\otimes\bigwedge^j\overline V$.

**Proposition.** The fixed representation of the diagonal compact
Cartan in the mixed exterior tensor is the permutation representation
on $j$-element subsets, inflated to the compact Weyl quotient through
its projection onto $S_n$. If $1\le j$ and $2j\le n$, the corresponding
inflated two-row deletion kernel embeds in the spherical multiplicity.

**Proof.** The diagonal compact Cartan acts by the same real signs
in each factor. A pair of coordinate wedges is fixed precisely when
its two subsets coincide. A monomial representative in the compact
normalizer permutes both subsets together. The two exterior reordering
signs agree, and the scalar from a column in the first factor times
the conjugate scalar from the second is one. Thus the Weyl action on
the diagonal basis is the stated permutation action. The spherical
multiplicity is its dual. The coordinate bilinear form identifies the
subset permutation representation with its dual, so the inclusion
of the deletion kernel yields the asserted embedding. $\square$

**Corollary.** Suppose the real matrix entries on $K$ are smooth.
Suppose the prescribed rotations are smooth curves through the
identity with the normalized exponential form of the
[[node:unitary_shimura.type_c_compact_root_weights|compact symplectic root calculation]].
Then every inflated two-row class in positive degree $j$ with $2j\le n$
occurs in the spherical petite Weyl constituent set.

**Proof.** Entrywise complex conjugation is real linear, so both
defining actions have smooth entries. On a common eigenbasis for
each defining rotation, conjugation negates the weights. Each
exterior weight in both factors therefore lies in $[-1,1]$, and
the mixed tensor has level at most two. The preceding embedding
and the [[node:unitary_shimura.spherical_petite_realization|spherical realization theorem]]
give the claimed occurrence. $\square$

**Proposition.** Let $k\geq0$. Mixed exterior contraction is a $K$-equivariant linear map from degree $k+1$ to degree $k$. On the Cartan-fixed spaces, the map in diagonal coordinates is the subset deletion map $D_{k+1}$.

**Proof.** On each exterior factor, apply the linear map sending $x_0\wedge\cdots\wedge x_k$ to the sum of $(-1)^i x_i\otimes(x_0\wedge\cdots\widehat{x_i}\cdots\wedge x_k)$. Pair the two removed factors by the coordinate bilinear pairing between $V$ and $\overline V$. This pairing is invariant under $K$ because the matrix of the conjugate action is the inverse transpose of the defining matrix. The exterior omission maps commute with the action on decomposable tensors, which span the exterior powers. Thus contraction is equivariant. On a diagonal basis tensor the pairing vanishes except when the two removed coordinates agree. The signs then multiply to one, and the resulting sum is exactly deletion of one element from the common subset. Linearity gives the asserted map on the Cartan-fixed spaces. $\square$

**Corollary.** If $2(k+1)\leq n$, the spherical multiplicity of the kernel of mixed exterior contraction in degree $k+1$ is the irreducible two-row deletion representation, inflated along the projection of the compact Weyl group onto $S_n$.

**Proof.** The Cartan-fixed representation of the kernel is the kernel of contraction on the Cartan-fixed representation of the mixed exterior tensor. In diagonal coordinates it is the deletion kernel by the proposition. The spherical multiplicity is its contragredient, and the coordinate bilinear form gives the self-duality of the deletion representation. Its irreducibility follows from the two-row theorem and surjectivity of the projection onto $S_n$. $\square$

**Proposition.** Let $m$ be a decreasing tuple with $k+1$ entries equal to $1$, $k+1$ entries equal to $-1$, and all remaining entries zero. In the mixed exterior tensor of degree $k+1$, the phase space of weight $m$ is a line generated by a highest-weight vector in the contraction kernel.

**Proof.** A tensor indexed by subsets $S,T$ has phase weight $\mathbf 1_T-\mathbf 1_S$. Take $S$ and $T$ to be the negative and positive supports of $m$, respectively. They are disjoint, so contraction kills the tensor. Each support has cardinality $k+1$, which determines the only pair of exterior subsets with weight $m$. If $i<j$, a nonzero action by $E_{ij}$ would give weight $m+e_i-e_j$. If either changed entry leaves $\{-1,0,1\}$, the weight cannot occur. Otherwise $m_i=m_j=0$ by the order of the tuple, and the shifted weight has $k+2$ positive coordinates. Such a weight cannot occur in exterior degree $k+1$. Thus all positive matrix units annihilate the tensor. $\square$

**Corollary.** The compact subrepresentation generated by the highest-weight line in the preceding proposition is irreducible and lies in the contraction kernel.

**Proof.** The compact representation is semisimple. Choose a simple submodule of the subrepresentation generated by the highest-weight vector, and project onto it along a compact-invariant complement. The projection of the generating vector is nonzero, because the projection is an intertwiner whose image contains the chosen simple submodule. It preserves the differential phase weight. The ambient phase space is a line, so the projection is a nonzero scalar multiple of the original vector. The simple submodule therefore contains that vector and equals the subrepresentation it generates. The contraction kernel is a compact subrepresentation containing the vector, so it contains this simple submodule. $\square$
