---
id: unitary_shimura.type_a_spherical_petite_realization
title: Realization of the two-row Weyl classes in type A
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.exterior_tensor_orbit_spherical
- unitary_shimura.type_a_compact_plane_rotation
- unitary_shimura.spherical_petite_realization
- unitary_shimura.classical_compact_single_edge_matrix
- unitary_shimura.linear_petite_spherical_sign
- unitary_shimura.petite_classical_classification
- unitary_shimura.trivial_spherical_petite_type
- unitary_shimura.orthogonal_exterior_weights
- unitary_shimura.orthogonal_isotropic_root_spaces
- unitary_shimura.type_a_compact_cayley_atlas
- unitary_shimura.type_a_compact_lie_algebra
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 10.9, p. 729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeASphericalPetiteRealization
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAPrescribedWeylPetite
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOrthogonalSphericalMultiplicity
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAPairedPlaneMultiplicity
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAConsecutiveSphericalMultiplicity
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACayleySphericalMultiplicity
  declarations:
  - Langlands.RealCoveringGroups.twoRowDeletionWeylType_mem_typeASphericalPetiteWeylConstituents
  - Langlands.RealCoveringGroups.exists_typeA_sphericalPetite_eq_WeylPetite
  - Langlands.RealCoveringGroups.exists_typeA_sphericalPetite_eq_WeylPetite_and_individual
  - Langlands.RealCoveringGroups.typeA_sphericalPetiteClassification_for_weylEquiv
  - Langlands.RealCoveringGroups.typeA_sphericalMultiplicity_irreducible_of_exterior_orbit
  - Langlands.RealCoveringGroups.typeA_sphericalMultiplicity_classEquiv_of_exterior_orbit
  - Langlands.RealCoveringGroups.typeA_sphericalMultiplicity_irreducible_of_isotropic_comparison
  - Langlands.RealCoveringGroups.typeA_sphericalMultiplicity_classEquiv_of_isotropic_comparison
  - Langlands.RealCoveringGroups.typeA_sphericalMultiplicity_irreducible_of_pairedPlaneRotations
  - Langlands.RealCoveringGroups.typeA_sphericalMultiplicity_classEquiv_of_pairedPlaneRotations
  - Langlands.RealCoveringGroups.typeA_sphericalMultiplicity_irreducible_of_consecutivePlaneRotations
  - Langlands.RealCoveringGroups.representation_eq_one_of_equiv
  - Langlands.RealCoveringGroups.typeAOrthogonalSphericalMultiplicity_classEquiv_of_reference_bound
  - Langlands.RealCoveringGroups.typeAOrthogonalSphericalMultiplicity_irreducible_of_reference_bound
verification:
  alignment: pending
---

# Realization of the two-row Weyl classes in type A

**Proposition.** Let $K=\operatorname{SO}(n)$ inside
$\operatorname{SL}(n,\mathbb R)$ and let $A$ be the determinant-one
diagonal Cartan. Suppose the matrix entries on $K$ and its inclusion
are smooth and the given normalized rank-one root homomorphisms
integrate to the smooth coordinate-plane inclusions. For every
integer $r$ with $1\leq r\leq n/2$, the two-row deletion representation
of degree $r$, transported along $N_K(A)/(A\cap K)\simeq S_n$,
belongs to the spherical petite Weyl constituent set for the given
normalized rotations.

**Proof.** Choose $r$ disjoint coordinate pairs and form the wedge of
the isotropic vectors $e_a+i e_b$ for those pairs. The orbit span of
the tensor square of this wedge is smooth and has level at most two
along the specified rotations. Its spherical multiplicity is the
irreducible deletion kernel. The compact Cartan intersection is
finite, so the realization proposition produces a petite compact
type with this Weyl multiplicity. $\square$

**Theorem.** Under the same smoothness and integration hypotheses, let $P$ be a based root system of type $A_{n-1}$. Suppose the prescribed planes for the ordered simple roots have successive coordinate pairs. For the Weyl identification sending their quarter rotations to the corresponding simple reflections, the spherical petite Weyl constituent set is the set of irreducible petite Weyl classes.

**Proof.** Consecutive simple roots have equal length, since their two Cartan integers are both $-1$. The chain therefore has one simple-root length. Every root is Weyl-conjugate to a simple root, so there is no embedded $G_2$. An adjacent pair of simple roots has consecutive indices in the chain. The compact rotations for those roots satisfy the double-bracket identities on their three coordinates, so their quarter rotations have no common negative eigenvector on a smooth compact representation of level at most two. The rank-two sign criterion therefore shows that any irreducible spherical petite constituent is Weyl-petite. Conversely, the based type $A$ classification for the same identification gives the trivial Weyl type and the two-row deletion representations. The trivial compact type realizes the first, and the proposition realizes all the others. $\square$

**Proposition.** Let $K=\operatorname{SO}(n)$ inside
$\operatorname{SL}(n,\mathbb R)$, equipped with a connected compact
Lie group structure with smooth matrix entries. Let $A$ be the
determinant-one diagonal Cartan and put $M=A\cap K$. Let $V$ be a
smooth irreducible finite-dimensional complex $K$-module with
$\operatorname{Hom}_M(V,\mathbb C)\ne0$. Choose disjoint coordinate
pairs $(p_i,q_i)$ and an isotropic basis $(b_x)_x$ such that each
$b_{p_i}$ and $b_{q_i}$ is a scalar multiple of $e_{p_i}+c e_{q_i}$
for some $c^2=-1$. Suppose the chosen smooth curves $\gamma_i$
through the identity act on this basis with eigenvalues
$e^{-it}$ on $b_{p_i}$, $e^{it}$ on $b_{q_i}$, and $1$ on the
other vectors. Let $Z_i=\gamma_i'(0)$. Assume the identification
of the complexified compact Lie algebra with the Lie algebra
of the paired form takes $iZ_i$ to the diagonal matrix with
entries $1$ at $p_i$ and $-1$ at $q_i$. Order the coordinate
pairs by an injective real diagonal with positive values on
the $p_i$, negative opposite values on the $q_i$, and zero on
any unpaired coordinate. If $V$ is spanned by the simultaneous
eigenspaces of $i\,d\rho(Z_i)$ with integral eigenvalues in
$[-2,2]$, then $\operatorname{Hom}_M(V,\mathbb C)$ is irreducible
for $N_K(A)/M$. Under the identification of this quotient with $S_n$,
the multiplicity is trivial or equivalent to the
[[node:unitary_shimura.exterior_tensor_orbit_spherical|deletion kernel]]
in a degree $r$ with $1\le r$ and $2r\le n$.

**Proof.** The compact highest-weight comparison embeds $V$ in
the tensor product of the two exterior powers determined by
its highest weight. A nonzero $M$-invariant functional yields
a nonzero $M$-fixed vector by averaging. Its image is fixed by
the determinant-one diagonal signs. Since both exterior degrees
are at most $n/2$, the sign criterion forces them to agree.
In degree zero the exterior tensor is a one-dimensional trivial
representation, so $V$ is trivial and the nonzero multiplicity has
trivial Weyl action. In positive degree,
the highest-weight image is proportional to the tensor square of
a wedge of disjoint isotropic coordinate vectors. The inverse
image of its compact orbit span is a nonzero invariant subspace
of $V$, and hence is all of $V$. The injection into the orbit
span induces an isomorphism on the nonzero spherical
multiplicity by compact complete reducibility and irreducibility
of the orbit multiplicity. The latter is the two-row deletion
representation of the common exterior degree. $\square$

**Corollary.** Let $K=\operatorname{SO}(n+1)$ in
$\operatorname{SL}(n+1,\mathbb R)$, with a connected compact Lie
group structure for which the matrix entries and all consecutive
coordinate rotations are smooth. Suppose that a smooth irreducible
finite-dimensional complex representation of $K$ has nonzero
spherical multiplicity and level at most two along the consecutive
rotations. Then its full spherical multiplicity is irreducible.

**Proof.** Take the planes $(2i,2i+1)$ and the remaining coordinate
when the dimension is odd. The paired orthogonal coordinate comparison
identifies the imaginary tangents with the paired diagonals and gives
eigenvalues $1$ and $-1$ for the corresponding imaginary matrix
derivatives on the defining space. Their exponentials give the
specified phases. The selected rotations are periodic and commute,
so the level bound supplies the required bounded integral joint
weight decomposition. Apply the preceding proposition. $\square$

**Corollary.** Equip the special orthogonal group of a finite coordinate
set with its Cayley atlas. Let $V$ be a smooth irreducible finite-dimensional
complex representation with nonzero spherical multiplicity for the
type $A$ compact Cartan. If $V$ has level at most two on one coordinate-plane
rotation, the full spherical multiplicity is irreducible and its Weyl
representation is trivial or a deletion kernel in the range stated above.

**Proof.** Any two coordinate-plane rotations are conjugate under the
special orthogonal group up to reversal of the parameter, so the level
bound holds on every coordinate plane. The smooth matrix isomorphism
for the [[node:unitary_shimura.type_a_compact_cayley_atlas|transported Cayley atlas]]
identifies the corresponding curve differentials, matrix entries and
spherical normalizer actions. Order the coordinates and use the
disjoint consecutive pairs for the paired-plane calculation. $\square$

**Theorem.** In the standard type $A$ setting of the preceding
theorem, suppose in addition that $K$ is a connected compact Lie
group with continuous group operations. Under the same Weyl
identification as in that theorem, the full spherical multiplicity
of every spherical petite compact type is irreducible and Weyl-petite.

**Proof.** The trivial compact Cartan type occurring in the restriction
gives a nonzero invariant vector. Averaging a linear functional
which is nonzero on this vector gives a nonzero invariant functional.
The prescribed root curves of the ordered simple roots are the
consecutive rotations by the integration hypothesis. The
preceding corollary makes the full spherical multiplicity irreducible.
The identity intertwiner exhibits it as a constituent of itself.
The constituent equality therefore implies its Weyl-petiteness.
$\square$
