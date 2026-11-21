---
id: unitary_shimura.type_c_prescribed_root_rotations
title: The prescribed normalized rotations in compact symplectic coordinates
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_c_mixed_exterior_tensor
- unitary_shimura.normalized_root_homomorphisms
- unitary_shimura.normalized_root_rotations
- unitary_shimura.lie_group_exponential
- unitary_shimura.symplectic_compact_cartan
- unitary_shimura.type_c_compact_root_weights
- unitary_shimura.linear_petite_spherical_sign
- unitary_shimura.type_c_compact_normalizer
- unitary_shimura.classical_signed_weyl_groups
- unitary_shimura.long_root_compact_adjoint
- unitary_shimura.petite_classical_classification
- unitary_shimura.trivial_spherical_petite_type
- unitary_shimura.symplectic_matrix_cartan
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 10.9, p. 729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCPrescribedRootRotations
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticGraphRootRotations
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCPrescribedRankTwo
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedMatrixQuarterReflection
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCPrescribedWeylReflection
  declarations:
  - Langlands.RealCoveringGroups.typeCPrescribedRootRotation_eq_normalizedExponential
  - Langlands.RealCoveringGroups.typeCPrescribedRootRotation_matrix_exponential
  - Langlands.RealCoveringGroups.symplecticCompactMatrixExponential_zero
  - Langlands.RealCoveringGroups.symplecticCompactMatrixExponential_add
  - Langlands.RealCoveringGroups.contMDiff_symplecticCompactMatrixExponential
  - Langlands.RealCoveringGroups.typeCNormalizedRootGenerator_eq_root_pair
  - Langlands.RealCoveringGroups.typeCPrescribedRootRotation_eq_exp_at_positions
  - Langlands.RealCoveringGroups.typeCPrescribedRootRotation_eq_exp_at_positions_of_matrix_exponential
  - Langlands.RealCoveringGroups.exists_compactSymplectic_projections_of_normalizedRootRotations
  - Langlands.RealCoveringGroups.exists_typeC_base_sphericalPetite_subset_WeylPetite
  - Langlands.RealCoveringGroups.exp_quarter_conj_eq_of_sl2
  - Langlands.RealCoveringGroups.exists_typeC_prescribedQuarter_weylEquiv
  - Langlands.RealCoveringGroups.exists_typeC_prescribedQuarter_weylEquiv_of_matrix_exponential
  - Langlands.RealCoveringGroups.exists_typeC_sphericalPetite_subset_WeylPetite_of_matrix_exponential
  - Langlands.RealCoveringGroups.exists_typeC_sphericalPetite_eq_WeylPetite_of_matrix_exponential
  - Langlands.RealCoveringGroups.signedSubsetWeylType_mem_typeCSphericalPetiteWeylConstituents_of_matrix_exponential
  - Langlands.RealCoveringGroups.twoRowDeletionWeylType_mem_typeCSphericalPetiteWeylConstituents_of_matrix_exponential
  - Langlands.RealCoveringGroups.exists_typeC_sphericalPetite_subset_WeylPetite
  - Langlands.RealCoveringGroups.exists_typeC_sphericalPetite_eq_WeylPetite
  - Langlands.RealCoveringGroups.signedSubsetWeylType_mem_typeCSphericalPetiteWeylConstituents_of_prescribedRotations
  - Langlands.RealCoveringGroups.twoRowDeletionWeylType_mem_typeCSphericalPetiteWeylConstituents_of_prescribedRotations
verification:
  alignment: pending
---

# The prescribed normalized rotations in compact symplectic coordinates

**Proposition.** Let a split Cartan subalgebra be identified with a
subalgebra of the diagonal symplectic Cartan by a Lie algebra
isomorphism. Suppose the group isomorphism to the real symplectic
group intertwines the Lie group exponential and the matrix exponential
through this Lie algebra isomorphism. For each normalized root
homomorphism and its prescribed compact rotation, the projected
curve has the form
$$
\exp\bigl(t(cE_{p,q}-c^{-1}E_{q,p})\bigr)
$$
for distinct symplectic positions $p,q$ and a nonzero real scalar $c$.
Here $E_{p,q}$ denotes the standard symplectic root matrix with
entry one at $(p,q)$.

**Proof.** The normalized rank-one homomorphism sends the upper root
vector into the prescribed root space. Its compatibility with the
Cartan involution sends the lower root vector into the opposite
root space. Both vectors are nonzero and satisfy the rank-one
bracket identity. The comparison with the diagonal symplectic
Cartan identifies these vectors with $cE_{p,q}$ and $c^{-1}E_{q,p}$.
The smooth one-parameter subgroup property identifies the projected
rotation with the exponential of its normalized compact generator,
which is the difference of the two vectors. The compatibility of
the exponentials gives the displayed formula. $\square$

**Corollary.** Suppose the projections of the prescribed rotations
are smooth curves in the compact symplectic matrix subgroup and
that the real matrix entries on this subgroup are smooth. Then the
signed subset representations in every exterior degree occur in
the spherical petite Weyl constituent set for those projected curves.

**Proof.** Apply the proposition to each normalized root
homomorphism. The projected curves belong to the compact
symplectic subgroup, so the
[[node:unitary_shimura.type_c_compact_root_weights|exterior weight and realization results]]
apply. $\square$

**Corollary.** Under the same hypotheses, every inflated two-row
class of degree $j$ with $1\le j$ and $2j\le n$ occurs in the
spherical petite Weyl constituent set for the projected normalized curves.

**Proof.** The proposition gives the normalized exponential form.
Apply the [[node:unitary_shimura.type_c_mixed_exterior_tensor|mixed exterior tensor realization]]. $\square$

**Corollary.** If the two chosen symplectic positions represent the
root functional and the projected curve is compact orthogonal, the
projected curve is the standard matrix exponential at those positions
with one of the two orientations of the real parameter.

**Proof.** The normalized opposite root coefficients at the specified
positions are reciprocal. Differentiating orthogonality forces them
to equal $1$ or $-1$. The exponential comparison gives the claimed
orientation. $\square$

**Corollary.** Suppose the Cartan subalgebra corresponds to the full
diagonal symplectic Cartan and the compact Weyl quotient is identified
with the root-system Weyl group by an isomorphism taking the prescribed
quarter rotations to their root reflections. Under the exponential
comparison and smoothness hypotheses, every irreducible constituent of
the spherical multiplicity of a petite compact representation is
petite as a Weyl representation.

**Proof.** Use the ordered diagonal symplectic base. Its adjacent pairs
satisfy the rank-two sign exclusions for the projected prescribed
rotations. The root system has no embedded subsystem of type $G_2$.
The [[node:unitary_shimura.linear_petite_spherical_sign|spherical sign comparison]]
therefore applies to every irreducible constituent. $\square$

**Proposition.** Let $H,E,F$ be elements of a complete real normed
algebra with $[E,F]=H$, $[H,E]=2E$, and $[H,F]=-2F$. If
$[X,E]=aE$ and $[X,F]=-aF$ for $a\in\mathbb R$, conjugation by
$\exp(\pi(E-F)/2)$ sends $X$ to $X-aH$.

**Proof.** The function
$$
X+\frac a2(\cos(2t)-1)H-\frac a2\sin(2t)(E+F)
$$
has derivative equal to its bracket with $E-F$ acting on the left.
Its value at $0$ is $X$. Multiplication on the left by
$\exp(-t(E-F))$ and on the right by $\exp(t(E-F))$ gives a constant
function. Evaluation at $t=\pi/2$ gives the stated reflection.
$\square$

**Corollary.** In positive rank, assume the split Cartan maps onto
the diagonal symplectic Cartan and the group and Lie algebra
identifications respect exponentiation. Each projected prescribed
quarter rotation lies in the compact normalizer. The compact Weyl
quotient admits an isomorphism with the root-system Weyl group that
sends each such class to its root reflection. Under the stated
smoothness hypotheses, every irreducible spherical petite constituent
is Weyl-petite for this identification.

**Proof.** Apply the proposition to the matrices of the normalized
root homomorphism. The diagonal element of the triple is the canonical
coroot, so the induced action on the diagonal Cartan is its coroot
reflection. The regular diagonal criterion for the compact normalizer
gives membership. The signed permutation of the matrix acts on the
first diagonal block by the same reflection. Its action on the dual
Cartan identifies its quotient class with the root reflection. The
preceding spherical sign comparison now applies. $\square$

**Corollary.** Under the hypotheses of the preceding corollary, the
spherical petite Weyl constituent set in positive-rank diagonal type $C$
is the set of irreducible petite Weyl representations for that
identification.

**Proof.** The preceding corollary proves the forward inclusion.
The [[node:unitary_shimura.petite_classical_classification|Weyl classification]]
in the same diagonal coordinates expresses every irreducible petite Weyl
representation as the trivial representation, an inflated two-row
representation, or a signed subset representation. The
[[node:unitary_shimura.trivial_spherical_petite_type|trivial compact type]]
and the two exterior tensor realizations give all three classes of
constituents. $\square$

**Proposition.** For the compatible symplectic matrix comparison on
the finite graph, every prescribed normalized compact rotation lifts
to a smooth one-parameter subgroup projecting to that rotation. Its
matrix image is in the orthogonal symplectic subgroup and has smooth
matrix entries. It equals $\exp(t\,d(Z_\alpha))$, where $Z_\alpha$ is
the original normalized tangent generator and $d$ is the compatible
matrix Lie algebra isomorphism.

**Proof.** Lift $Z_\alpha$ by the differential of the original
projection and exponentiate its scalar multiples. Naturality of the
exponential identifies the resulting projection with the prescribed
one-parameter subgroup. These projected points are fixed by the
original Cartan involution, so the symplectic matrices are orthogonal
by the [[node:unitary_shimura.symplectic_matrix_cartan|compact image comparison]].
Naturality on the matrix factor gives the indicated exponential.
$\square$

For the orientation comparison at prescribed positions, the matrix
exponential identity and orthogonality suffice. The root-space
calculation gives coefficients $c$ and $c^{-1}$ on opposite standard
root matrices, and orthogonality forces $c=1$ or $c=-1$. This gives
one orientation for the whole projected curve, including the finite
graph comparison.

The same exponential identity determines the inverse of a quarter
rotation by replacing $t$ with $-t$. Conjugation on the diagonal
Lie Cartan then acts by the prescribed root coreflection, so the
compact normalizer class of the quarter rotation corresponds to
the indexed root reflection. The constituent equality and the
individual irreducibility and petiteness assertions use this
Weyl group isomorphism.
