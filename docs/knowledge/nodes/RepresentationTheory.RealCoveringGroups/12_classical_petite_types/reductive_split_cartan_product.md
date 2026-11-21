---
id: unitary_shimura.reductive_split_cartan_product
title: The original split Cartan in the reductive decomposition
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.ambient_cartan_root_normalization
- unitary_shimura.cartan_ideal_decomposition
- unitary_shimura.original_component_root_family
- unitary_shimura.spherical_central_quotient
- unitary_shimura.type_a_original_cartan
- unitary_shimura.type_d_original_cartan
- root_data.split_cartan_lie_basis
- classical_and_exceptional_groups.type_b_matrix_killing
- unitary_shimura.symplectic_matrix_killing
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 10.9, p. 729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ReductiveSplitCartanProduct
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitCenterSphericalPetite
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ClassicalSimpleMatrixCartan
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalPetiteRootPairingEquiv
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ReferenceProductFaithfulMatrix
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ReferenceProductCartan
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.FaithfulLieHomLift
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.MatrixReferenceIntegration
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.MatrixReferenceCompact
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalReferenceIntegration
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticReferenceIntegration
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ReferenceRootRotations
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalReferenceCartan
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDReferenceSphericalPetite
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBReferenceSphericalPetite
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAReferenceSphericalPetite
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCReferenceSphericalPetite
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ReferenceProductRotations
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ReferenceProductClassification
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SemisimplePetiteReference
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ClassicalSimplePetiteReference
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteSimplePetiteReference
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ReductivePetiteReferenceCartan
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SemisimpleReferenceRootFamily
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactIdentityReference
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalClassicalReferenceFamily
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalClassicalPetiteIdentity
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalClassicalPetiteClassification
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedCompactness
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticMatrixKilling
  declarations:
  - Langlands.RealCoveringGroups.exists_reductiveLieEquiv_center_derived_of_splitCartan
  - Langlands.RealCoveringGroups.exists_semisimpleLieEquiv_prod_of_splitCartan
  - Langlands.RealCoveringGroups.exists_splitCenter_sphericalPetiteComparison
  - Langlands.RealCoveringGroups.isKilling_typeDMatrix
  - Langlands.RealCoveringGroups.exists_lieEquiv_typeA_map_cartan_of_hasCartanType
  - Langlands.RealCoveringGroups.exists_lieEquiv_typeD_map_cartan_of_hasCartanType
  - Langlands.RealCoveringGroups.exists_classical_matrixLieEquiv_map_cartan
  - Langlands.RealCoveringGroups.isPetiteWeylRepresentation_iff_of_rootPairingEquiv
  - Langlands.RealCoveringGroups.sphericalPetiteClassification_iff_of_rootPairingEquiv
  - Langlands.RealCoveringGroups.exists_product_faithfulCartanMatrix
  - Langlands.RealCoveringGroups.exists_splitCenter_faithfulCartanMatrix
  - Langlands.RealCoveringGroups.cartanFixedSubgroup_splitCenterInvolution
  - Langlands.RealCoveringGroups.groupLieAlgebraProdEquiv
  - Langlands.RealCoveringGroups.homLieDifferential_prodCongr
  - Langlands.RealCoveringGroups.cartanFixedSubgroup_prodCongr
  - Langlands.RealCoveringGroups.exists_referenceProduct_compactLieStructure
  - Langlands.RealCoveringGroups.centralizer_exponentialSubgroup_prod
  - Langlands.RealCoveringGroups.isLieAbelian_splitCenter
  - Langlands.RealCoveringGroups.exists_smoothHom_lift_of_injective
  - Langlands.RealCoveringGroups.exists_matrixReferenceIntegration
  - Langlands.RealCoveringGroups.exists_referenceCompact_lieStructure
  - Langlands.RealCoveringGroups.exists_orthogonalReferenceIntegration
  - Langlands.RealCoveringGroups.exists_symplecticReferenceIntegration
  - Langlands.RealCoveringGroups.exists_referenceMatrixHom
  - Langlands.RealCoveringGroups.isCompact_orthogonalGroup_matrix
  - Langlands.RealCoveringGroups.symplecticNegativeTranspose
  - Langlands.RealCoveringGroups.exists_reference_normalizedRootRotations
  - Langlands.RealCoveringGroups.orthogonalReferenceCartan_preimage_and_finite
  - Langlands.RealCoveringGroups.exists_typeDReference_sphericalPetite_with_quarter_turns
  - Langlands.RealCoveringGroups.exists_typeBReference_sphericalPetite_with_quarter_turns
  - Langlands.RealCoveringGroups.exists_typeAReference_sphericalPetite_with_quarter_turns
  - Langlands.RealCoveringGroups.exists_typeCReference_sphericalPetite_with_quarter_turns
  - Langlands.RealCoveringGroups.normalizedRootRotation_prod_projections
  - Langlands.RealCoveringGroups.exists_referenceProduct_sphericalPetite_with_quarter_turns
  - Langlands.RealCoveringGroups.HasSphericalPetiteClassificationForNormalizedRoots
  - Langlands.RealCoveringGroups.hasSphericalPetiteClassificationForNormalizedRoots_prod
  - Langlands.RealCoveringGroups.SemisimplePetiteReference
  - Langlands.RealCoveringGroups.SemisimplePetiteReference.exists_prod
  - Langlands.RealCoveringGroups.isEmpty_embeddedG2_of_rootPairingEquiv
  - Langlands.RealCoveringGroups.exists_semisimplePetiteReference_of_classicalSimpleCartan
  - Langlands.RealCoveringGroups.exists_semisimplePetiteReference_of_simpleIdeals
  - Langlands.RealCoveringGroups.exists_semisimplePetiteReference_of_subsingleton
  - Langlands.RealCoveringGroups.HasClassicalSimpleCartanTypes
  - Langlands.RealCoveringGroups.exists_semisimplePetiteReference_of_classicalTypes
  - Langlands.RealCoveringGroups.exists_reductivePetiteReference_cartan
  - Langlands.RealCoveringGroups.exists_derivedLieEquiv_snd_of_splitCenter
  - Langlands.RealCoveringGroups.exists_semisimpleReference_sphericalPetite_of_prescribed_roots
  - Langlands.RealCoveringGroups.exists_reductiveReference_sphericalPetite_of_semisimple
  - Langlands.RealCoveringGroups.exists_compactIdentity_range_in_ambientIdentity
  - Langlands.RealCoveringGroups.exists_classical_reductive_reference_of_prescribed_roots
  - Langlands.RealCoveringGroups.HasClassicalDerivedCartanTypes
  - Langlands.RealCoveringGroups.exists_originalClassicalIdentity_sphericalPetite
  - Langlands.RealCoveringGroups.exists_originalClassical_petite_iff_and_individual
  - Langlands.RealCoveringGroups.exists_originalClassical_petite_classification
verification:
  alignment: pending
---

# The original split Cartan in the reductive decomposition

**Proposition.** Let $K_1$ and $K_2$ be compact Lie subgroups of
$G_1$ and $G_2$, respectively. Give their product subgroup the Lie
structure transported from $K_1\times K_2$. A specified normalized
rotation into the product compact subgroup projects to smooth
one-parameter subgroups into $K_1$ and $K_2$. The tangent generators
of their ambient projections are exactly the two coordinates of
the tangent generator of the original ambient curve. If one of these
coordinates is zero, the corresponding compact projection is
identically the identity.

**Proof.** The compact projections are smooth homomorphisms. After
the inclusions into $G_1$ and $G_2$, each projection is the
corresponding ambient projection of the original curve. By the
chain rule its derivative is the appropriate coordinate. A smooth
one-parameter subgroup with zero tangent generator is constant at
the identity by uniqueness of the exponential curve. The compact
inclusions are injective. $\square$

**Corollary.** Suppose the Cartan roots and coroots decompose into
the two factors, with no embedded $G_2$ in either factor. Suppose
further that the projected rank-one homomorphism is normalized in
the factor of its root and vanishes in the other factor. If each
factor has the spherical classification for its projected family,
with the prescribed quarter turns representing the reflections,
the product has both assertions with the original prescribed
product family and the prescribed quarter turns.

**Proof.** For a root of the first factor the second rotation is
identically the identity, and for a root of the second factor the
first rotation is identically the identity. Under the compact
product equivalence the original rotation is therefore the
corresponding factor rotation with identity in the other factor.
Apply the product classification to these factor rotations. This
identification preserves their compact tangent generators and
their values at $\pi/2$. $\square$

Call the spherical classification *valid for normalized root
families* if, for each family of normalized rank-one maps and
the corresponding normalized rotations, both spherical assertions
hold for some Weyl identification carrying every prescribed quarter
turn to its root reflection.

**Proposition.** This assertion is preserved by taking the product
of two semisimple reference groups with their splitting Cartans and
compact fixed subgroups, provided both factor root systems contain
no embedded $G_2$.

**Proof.** Transport the product Lie algebra to the tangent Lie
algebra using the differentials of the projections. The product
Cartan decomposition supplies the root and coroot identities. For
each root, the rank-one map has zero projection on the other
factor. Its projection to the indicated factor is nonzero and
satisfies the diagonal, weight, and involution identities.
Its compact generator is fixed by the factor involution, hence
belongs to the actual compact differential range. It is therefore
normalized. Apply the preceding corollary. $\square$

A *semisimple reference group with the spherical classification*
consists of a connected real Lie group with a smooth faithful matrix
representation and an involution acting by inverse transpose. It has
a connected compact fixed subgroup, a splitting Cartan on which the
involution acts by negation, and a nondegenerate Killing form. Its
exponential Cartan centralizer has finite intersection with the compact
subgroup. Its root system contains no embedded $G_2$, and its spherical
classification is valid for normalized root families.

**Proposition.** The product of two such groups again has these
properties, with tangent Lie algebra the product of the given tangent
Lie algebras.

**Proof.** The block diagonal matrix representation is faithful and
intertwines the involution with inverse transpose. The compact fixed
subgroup and Cartan centralizer are the respective products. Their
intersection is finite since both factor intersections are finite.
The Killing form of the product is nondegenerate and the splitting
Cartan is the product Cartan. The root decomposition excludes an
embedded $G_2$ in the product, and the preceding proposition supplies
the classification for each normalized family. $\square$

The split vector centre has trivial compact subgroup. The projection
from the compact subgroup of the product with the centre to the
semisimple compact subgroup is a Lie group isomorphism for the
transported charts. The split-centre comparison retains this smooth
isomorphism and its underlying second projection along with the two
spherical assertions and prescribed reflections.

**Proposition.** Adjoin a real vector group to a semisimple reference
group. The Cartan of the resulting Lie algebra is the product of the
full vector Lie algebra with the semisimple Cartan. It is a splitting
Cartan and the product involution acts on it by negation. The exponential
Cartan centralizer is the inverse image of the semisimple Cartan
centralizer under the second projection.

**Proof.** The vector Lie algebra is abelian, and its entire Lie algebra
is its Cartan. The Cartan and triangularizability assertions follow from
the product Cartan theorem. The differential of inversion is negation,
and the product differential has the two given components. The vector
group centralizes its entire exponential subgroup. The product formula
for exponential centralizers proves the last assertion. $\square$

**Proposition.** Suppose a reductive Lie algebra is isomorphic to a
product of an abelian Lie algebra and a Lie algebra with nondegenerate
Killing form. Then the second projection restricts to an isomorphism
from the original derived Lie algebra onto the second factor. If the
original splitting Cartan maps onto the product Cartan, this restriction
sends its intersection with the derived ideal onto the second Cartan.

**Proof.** The first projection vanishes on brackets, hence on the
derived algebra. The second projection vanishes on the original
centre since it is surjective and its target has zero centre. The
sum of the original centre and derived algebra is the whole algebra.
Thus the second projection is surjective on the derived algebra.
Injectivity follows from the vanishing of the first projection there.
The Cartan assertion follows by restricting the product Cartan identity
to the derived algebra and using surjectivity. $\square$

**Proposition.** A Cartan- and involution-preserving Lie isomorphism
to the semisimple reference group transports the specified rank-one
family. In the root indexing of the source, its spherical classification
then uses the exact transported ambient compact generators and quarter
turns.

**Proof.** The root-pairing isomorphism identifies roots by their
values on the Cartan. Transport the normalized homomorphisms by the
given Lie isomorphism and take their reference normalized rotations.
Their ambient derivatives are the images of the specified generators.
Apply the reference spherical classification, compose the Weyl
identification with the inverse root-pairing isomorphism, and reindex
the rotations and representatives by the source roots. $\square$

**Proposition.** Adjoining the split vector centre preserves the two
spherical assertions and the prescribed quarter turns. The compact
subgroup remains connected, and the ambient tangent generator of a
lifted rotation is the pair consisting of zero and the original
semisimple tangent generator.

**Proof.** Lift each given rotation by the identity in the centre.
The split-centre comparison preserves its representative in the
normalizer quotient and both assertions. The compact isomorphism
identifies the new compact subgroup with the connected semisimple
compact group. Its ambient inclusion is the constant identity in
the first coordinate and the given smooth inclusion in the second.
The chain rule gives the asserted derivative. $\square$

**Proposition.** The image of the compact identity component in
the ambient identity component has its transported compact Lie
group structure. Its inclusion, followed by the ambient identity
component inclusion, has the same differential range as the inclusion
of the full compact subgroup. Every specified compact rotation lifts
to this image, with the same projected tangent and values.

**Proof.** The compact identity component lies in the ambient
identity component by continuity. The injective map to its image
transports the charts. The inclusion of the compact identity component
into the compact subgroup is open and has invertible differential.
Thus the chain rule gives the differential range assertion. A smooth
rotation starting at the identity lies in the compact identity
component, so it lifts along the compact isomorphism. The lifted
curve has identical ambient values, hence identical ambient
derivative. $\square$

**Proposition.** For a split reductive group whose simple Lie ideals
have classical Cartan types, there is a connected faithful reference
group with an isomorphism of tangent Lie algebras respecting the split
Cartans and the differentials of the involutions. Every specified
normalized rotation has a reference rotation whose ambient tangent is
its image. For the same reference rotations, both spherical assertions
hold and the quarter-turn classes are the root reflections.

**Proof.** Choose the reference for the derived Lie algebra and adjoin
a vector group of the dimension of the centre. The respective centre
and derived isomorphisms give an isomorphism of the full tangent Lie
algebras. Correct it to intertwine both Cartans and involutions. Its
second projection restricts to the derived Cartans. The original
normalized homomorphisms take values in the original derived ideal,
and restriction of roots identifies the original roots with those of
the derived Cartan. Transport the normalized homomorphisms by the
derived isomorphism and apply the semisimple reference classification.
Adjoining the trivial compact central coordinate retains all the
prescribed classes and gives the required full tangent identities.
$\square$

The *classical derived Cartan condition* on a reductive Lie algebra
means that its Cartan restricted to the derived ideal has classical
simple Cartan types.

**Proposition.** Under that condition the original compact identity
subgroup, in the original real identity component, has both spherical
assertions for its prescribed normalized rotations. The quarter turns
give the reflections of the original roots, identified with the roots
of the derived Cartan by restriction.

**Proof.** Construct the matched reference and the finite common cover.
The reference group is connected, so its covering projection is onto
the full reference group. The source Cartan on the original real
identity component is the centralizer of its Cartan exponential
subgroup. The reference Cartan is its corresponding exponential
centralizer. The matched involutions identify the compact tangent
subspaces, while the matched normalized maps identify the ambient
tangents of the specified rotations. The finite common-cover comparison
gives the quotient isomorphism on the two compact subgroups and both
spherical assertions. It identifies the specified quarter-turn
representatives through their common lifted curves. $\square$

**Lemma 10.9.** Let $G$ be a classical split linear group in the
setting of Definition 4.1. For the actual compact normalizer quotient,
choose the Weyl identification assigning to each prescribed quarter
turn the reflection of its root. For every pseudospherical character
$\delta$ of $M$, the classes in $\Sigma_W(G,\delta)$ are precisely the
irreducible petite Weyl classes. If an irreducible petite $K$-type
$\mu$ contains $\delta$, the entire multiplicity representation
$V_\mu[\delta]$ is irreducible and petite.

**Proof.** Construct the normalized family for the original split
torus and original Cartan involution. The preceding proposition gives
both spherical assertions on the original compact identity subgroup.
The full compact component comparison extends these assertions and
preserves the quarter-turn classes in the actual normalizer quotient.
The root and coroot identifications on the derived Cartan follow by
restriction and by the diagonal generator of each normalized
$\mathfrak{sl}_2$ map. Finally, a pseudospherical character extends
to a character of the component group. Twisting by the inverse of
this extension preserves the compact level and identifies each
multiplicity with the spherical multiplicity as a Weyl representation.
The inverse twist gives the converse inclusion of constituent classes.
$\square$

**Proposition.** A split simple Lie algebra of classical Cartan type
is the tangent algebra of a semisimple reference group as above, with
the given splitting Cartan carried to the reference Cartan.

**Proof.** Choose a base of the prescribed Cartan root system. Its
canonical type supplies the Lie isomorphism to the corresponding
diagonal matrix Cartan. For type $A$ use the special linear group.
For types $B$ and $D$ integrate the paired signature orthogonal Lie
algebra. In type $C$ integrate the symplectic Lie algebra. The
reference calculations supply the compact subgroup, the finite Cartan
intersection, and the spherical assertions for the normalized families.
The roots of a classical irreducible root system have Cartan integers
between $-2$ and $2$, so there is no embedded $G_2$. This condition
is preserved by the induced isomorphism of root pairings. $\square$

**Proposition.** Suppose a nonzero finite-dimensional semisimple
Lie algebra has a semisimple reference group for each of its simple
ideals. There is a semisimple reference group for the whole Lie
algebra.

**Proof.** There are finitely many simple ideals. They are independent
and their sum is the whole Lie algebra. For a nonempty subset of the
simple ideals, apply induction on the size of the subset. A singleton
has the given reference group. On adjoining one ideal to a nonempty
subset, its intersection with the sum of the other ideals is zero.
The bracket between the two summands lies in the intersection and
therefore vanishes. Addition gives a Lie isomorphism from the product
onto their sum. Take the product of the two reference groups and apply
the preceding proposition. $\square$

If the Lie algebra is zero, take the one-element reference group.
Its Cartan and compact subgroup coincide, and its root system is
empty. The rootless spherical theorem supplies both assertions,
and there are no quarter turns to consider.

A splitting Cartan in a semisimple Lie algebra has *classical
simple Cartan types* if the root system of its intersection with
each simple ideal has canonical Cartan type $A$, $B$, $C$, or $D$.
For every such Cartan the preceding propositions construct a
semisimple reference group of the entire Lie algebra, including
the case of the zero Lie algebra.

**Proposition.** Let $\mathfrak g$ be a finite-dimensional real
reductive Lie algebra with centre $\mathfrak z$, derived ideal
$\mathfrak d$ and splitting Cartan $\mathfrak a$. Let $\theta$
be a Lie automorphism acting by negation on $\mathfrak a$.
The addition isomorphism $\mathfrak z\times\mathfrak d\to
\mathfrak g$ identifies $\mathfrak a$ with
$\mathfrak z\times(\mathfrak a\cap\mathfrak d)$ and intertwines
$\theta$ with negation on $\mathfrak z$ and its restriction
to $\mathfrak d$. Every homomorphism from
$\mathfrak{sl}_2(\mathbb R)$ has zero central projection.

**Proof.** The centre lies in the Cartan. Under the addition
isomorphism, subtracting the central summand proves the
Cartan identity. The derived ideal is characteristic and
the centre lies in the subspace negated by $\theta$.
The assertion about rank-one maps follows because
$\mathfrak{sl}_2(\mathbb R)$ equals its derived algebra. $\square$

**Proposition.** For complementary ideals of a semisimple Lie
algebra, the addition isomorphism identifies the splitting Cartan
with the product of its intersections with the ideals. It carries
their restricted Cartan involutions to the given Cartan involution.

**Proof.** The two complementary projections take the given
Cartan into itself. Both ideals are preserved by the given Cartan
involution. The two assertions follow by adding the actual
projections and their images under the involution. $\square$

**Proposition.** Let $\mathfrak l$ be a finite-dimensional split
simple real Lie algebra with splitting Cartan $\mathfrak h$.
If the Cartan matrix of a base is of type $A_r$, then a Lie
isomorphism from $\mathfrak l$ to $\mathfrak{sl}_{r+1}(\mathbb R)$
carries $\mathfrak h$ onto the trace-zero diagonal Cartan. If the
Cartan matrix is of type $D_r$ with $r\geq 4$, then a Lie isomorphism
from $\mathfrak l$ to the split even orthogonal Lie algebra on
$2r$ coordinates carries $\mathfrak h$ onto the diagonal Cartan
in its hyperbolic basis.

**Proof.** The centre of each matrix Lie algebra is contained in
its diagonal Cartan by self-normalization. For the special linear
algebra, commutation with the off-diagonal matrix units makes all
diagonal entries equal, and their sum is zero. For the even
orthogonal algebra, write the diagonal entries as $(h,-h)$.
For distinct $i,j$, commutation with the vectors of weights
$h_i-h_j$ and $h_i+h_j$ gives $h_i=h_j$ and $h_i=-h_j$.
Thus the centres vanish. In each algebra, negative transpose gives
a positive definite twisted Killing form on the derived ideal by
the faithful matrix representation. Hence the solvable radical is
central, so the Killing form is nondegenerate. The ordered simple
roots of the two diagonal Cartans have the required Cartan matrices.
The isomorphism determined by bases with the same Cartan matrix
carries the specified Cartans onto one another. $\square$

**Corollary.** If the canonical Dynkin type of $\mathfrak l$ is
classical, a Lie isomorphism carries its splitting Cartan to the
diagonal Cartan of one of the four standard matrix Lie algebras.
The ranks in the four cases satisfy $r\geq 1$ in type $A$,
$r\geq 2$ in type $B$, $r\geq 3$ in type $C$, and $r\geq 4$
in type $D$.

**Proof.** The rank restrictions are part of the canonical Dynkin
classification. Apply the Cartan-preserving matrix isomorphism for
the indicated type. $\square$

**Proposition.** Let $e$ be an isomorphism of finite reduced
crystallographic real root systems, let $\Delta$ be a base of the
source, and let $e_W$ be the induced isomorphism of Weyl groups.
A representation of the target Weyl group is petite for $e\Delta$
if and only if its pullback along $e_W$ is petite for $\Delta$.
Consequently, composing the identification of a compact
normalizer quotient with $e_W$ preserves both spherical
classification assertions. A class represented by a prescribed
quarter turn is carried to the reflection of the image root.

**Proof.** The root indices, the pairings, and linear independence
are preserved by $e$, so adjacency is preserved. Containment of
the sign representation for the two reflections is equivalent to
the existence of a nonzero vector on which each reflection acts
by minus one. This condition is unchanged by pullback, since $e_W$
identifies the two reflections with the reflections of the image
roots. An embedded $G_2$ is specified by an ordered pair whose
Cartan pairing is $-3$. Its long roots are preserved by the
isomorphism since they are the negatives and the three specified
linear combinations of the two roots. Applying these observations
to $e$ and its inverse transports both sign exclusions. The two
spherical assertions follow by applying the equivalence to each
representation of the same compact normalizer quotient. $\square$

**Proposition.** Suppose that each of two real Lie groups has a
faithful smooth real matrix representation in which its specified
involution acts by inverse transpose. Then the product group has
such a representation for the product involution. The additive
group of $\mathbb R^r$ also has such a representation for negation,
and its subgroup fixed by negation is trivial.

**Proof.** Take the block diagonal matrix of the two given
representations. Matrix multiplication, inversion, and transpose
act on the two blocks separately. The linear map forming the
block diagonal matrix is smooth, and its two diagonal block
projections recover the factors. For $\mathbb R^r$, exponentiate
the coordinates and place them on the diagonal. This gives a
smooth homomorphism by the exponential addition law. Injectivity
follows from injectivity of real exponentiation. Negating the
coordinates inverts this diagonal matrix. A vector fixed by
negation is zero. $\square$

**Proposition.** The tangent Lie algebra of the product is the
product of the two tangent Lie algebras under the differentials
of the projections. The differential of the product involution
acts by the two factor differentials. Its fixed subgroup is the
product of the two fixed subgroups. For two Lie subspaces, the
centralizer of the exponential subgroup of their product is the
product of the two corresponding centralizers. The tangent
Lie algebra of the split central vector group is abelian. The
product fixed subgroup has the product compact Lie structure
with smooth inclusion whenever the factors do.

**Proof.** The two differentials of projections are the tangent
coordinate projections. Naturality of the differential identifies
the differential of the product involution, and its fixed points
are determined in each coordinate separately. Naturality of the
exponential identifies the set of product exponentials with the
product of the two sets of exponentials. Each set contains the
identity. Taking the centralizer of the subgroup generated by
this product is equivalent to centralizing the product itself.
The centralizer of a product of nonempty sets is the product of
their centralizers. In the split centre, inversion is an
automorphism and its differential is minus the identity. It
preserves the Lie bracket, which therefore equals its negative
on every pair of tangent vectors and vanishes. The coordinate
isomorphism transports the compact product charts to the fixed
subgroup, and its inclusion is the product of the two factor
inclusions. $\square$

**Lemma.** Let $G,H,L$ be finite-dimensional real Lie groups,
with $G$ connected. Let $p:H\to L$ be a smooth injective
homomorphism and let $r:G\to L$ be a smooth homomorphism. If a
Lie algebra homomorphism $\varphi:\operatorname{Lie}(G)\to
\operatorname{Lie}(H)$ satisfies $d p\circ\varphi=d r$, then
there is a smooth homomorphism $q:G\to H$ satisfying $p q=r$
and $d q=\varphi$.

**Proof.** Integrate the graph of $\varphi$ as a connected
immersed Lie subgroup of $G\times H$, with projections
$\pi_G$ and $\pi_H$. The two homomorphisms $p\pi_H$ and
$r\pi_G$ have equal differentials and therefore agree by
connectedness. Injectivity of $p$ and of the inclusion of the
graph now implies injectivity of $\pi_G$. The differential of
$\pi_G$ is an isomorphism, so $\pi_G$ is a local diffeomorphism.
Its image is an open subgroup of $G$, hence equals $G$. Set
$q=\pi_H\pi_G^{-1}$. The claimed identities follow from the
graph differential and the equality of the two homomorphisms.
$\square$

**Proposition.** Let $\mathfrak l\subseteq\mathfrak{gl}_n(\mathbb R)$
be a Lie subalgebra stable under negative transpose.
Its connected immersed integration in $\mathrm{GL}_n(\mathbb R)$
has a smooth involution inducing negative transpose on
$\mathfrak l$ and inverse transpose on the image of the group.

**Proof.** The injective immersion of the integration induces
an isomorphism onto $\mathfrak l$. Via that isomorphism,
negative transpose defines an automorphism of the tangent
Lie algebra. The matrix inverse transpose has this derivative.
Apply the lemma to the inclusion and its composite with matrix
inverse transpose. The resulting lift is involutive by
injectivity of the inclusion and involutivity of matrix inverse
transpose. Its inverse is therefore smooth. $\square$

**Corollary.** In the situation of the proposition, let $N$ be
a subgroup of the reference group. Suppose that its matrix image
is the image of a faithful smooth representation of a connected
compact Lie group $K$, and that the differential of the latter
representation lands in $\mathfrak l$. Then the identification
$K\to N$ transports its compact Lie group structure to $N$ with
its ambient topology, and the inclusion of $N$ is smooth.

**Proof.** The homomorphism from $K$ lifts through the faithful
inclusion by the lemma. The matrix image equality and faithfulness
identify the image of the lift with $N$. The lift factors through
a continuous isomorphism to $N$. A continuous bijection from
a compact space to a Hausdorff space is a homeomorphism.
Transporting the compact charts gives the stated smooth
inclusion. $\square$

**Corollary.** For the diagonal form with signature $(p,q)$
in dimension at least three, the connected integration of its
orthogonal Lie algebra has the fixed subgroup
$\mathrm{SO}(p)\times\mathrm{SO}(q)$ in its block diagonal
matrix realization. The given compact Lie group structure on
that product is the structure on the fixed subgroup with its
ambient topology.

**Proof.** The signature matrix has square one. Hence negative
transpose acts by conjugation with that matrix on the
orthogonal Lie algebra, and the proposition applies. The
connected matrix image preserves the signature form and has
determinant one. Its fixed subgroup is the block product by the
orthogonal compact-image comparison, applied with the identity
as source projection. Differentiation of preservation of the
signature form puts the tangent of the block product in the
orthogonal Lie algebra. The preceding corollary gives the
compact charts and the smooth inclusion. $\square$

**Corollary.** The connected reference integration of the real
symplectic Lie algebra has the standard orthogonal symplectic
group as its compact fixed subgroup.

**Proof.** Negative transpose preserves the symplectic Lie
algebra. The connected matrix group preserves the symplectic
form because its tangent algebra is skew-adjoint for that form.
Therefore every fixed point is represented by an orthogonal
symplectic matrix. Conversely, the standard compact symplectic
group is connected and its matrix differential is symplectic.
Its inclusion lifts to the reference group. The lift is fixed
under the lifted inverse transpose since all of its matrices
are orthogonal. Faithfulness identifies the fixed subgroup
with this compact image, and its charts transport along the
lift. $\square$

**Proposition.** Let a Cartan-preserving Lie isomorphism carry
a splitting Cartan and its involution to those of a reference
group. A prescribed family of normalized rank-one homomorphisms
on the source gives normalized rank-one homomorphisms and smooth
rotations on the reference compact fixed subgroup. Each
projected reference rotation is the exponential of the
corresponding transported compact generator.

**Proof.** The root isomorphism identifies the eigenvalue
equations on the two Cartans. Composition transports the
nonzero rank-one homomorphism, the diagonal vector, and
intertwining of the involutions. The compact generator is
fixed by the target involution because the rank-one compact
generator is fixed by negative transpose. Therefore it is in
the differential image of the actual compact fixed subgroup.
The normalized rotation existence theorem gives the rotation
with that projected generator. The one-parameter subgroup
identity identifies its projection with the asserted
exponential. $\square$

**Corollary.** In a faithful orthogonal reference realization,
suppose the specified splitting Cartan has the paired matrix
directions indexed by the negative coordinates. Its exponential
centralizer is the inverse image of the corresponding paired
Cartan matrices, and the upper-right blocks of those images
attain all paired directions. Its intersection with the compact
block product is finite.

**Proof.** The centralizer of the exponential subgroup is the
centralizer of the exponential set. In the faithful matrix
realization this is the inverse image of the paired Cartan
matrices. Exponentiating each paired direction and using
surjectivity of the real hyperbolic sine gives all upper-right
blocks. In the compact intersection the paired Cartan matrices
are simultaneous signs on the paired coordinates. Faithfulness
and the compact block identification give an injection into
the finite set of these signs. $\square$

**Proposition.** In the faithful connected even orthogonal
reference group of rank at least four, take the pullback of the
diagonal splitting Cartan in hyperbolic coordinates. For every
prescribed normalized root rotation family, the spherical
petite classification holds on the actual compact fixed group.
The Weyl group isomorphism sends the class of every prescribed
quarter rotation to the reflection of its root.

**Proof.** The paired coordinate equivalence takes the prescribed
Cartan to the paired directions and identifies its roots with the
type $D$ coordinate roots. Every prescribed rotation projects to
a paired plane rotation up to reversal, and both relative signs
occur on any chosen reference plane. Therefore the compact
matrix classification gives both assertions with the based
even signed Weyl isomorphism. The paired Cartan comparison and
the smooth compact isomorphism transport the multiplicity
representations to the reference group. In the same quotient
comparison the prescribed quarter rotations act on the Cartan
by the respective coroot reflections. This gives the assertion
for every prescribed representative. $\square$

**Proposition.** The corresponding assertions hold on the
faithful connected odd orthogonal reference group of rank at
least two, for the pullback of the diagonal splitting Cartan
and its prescribed normalized root rotation family.

**Proof.** The paired Cartan identifies the roots with the
type $B$ coordinate roots. The projected rotations are the
paired plane rotations of the long roots and the doubled plane
rotations of the short roots. The family contains both relative
signs for the reference long planes and the reference doubled
rotation. Apply the type $B$ matrix classification and transport
it through the compact isomorphism and the signed Weyl quotient.
The coroot reflection formula gives the asserted class of each
quarter rotation under that same quotient comparison. $\square$

**Proposition.** For the standard real special linear group
in its cofactor atlas, the diagonal Cartan is the exponential
centralizer of the trace-zero diagonal Lie algebra, and the
orthogonal compact subgroup is the fixed subgroup of inverse
transpose. Both spherical petite assertions hold for each
prescribed normalized rank-one family, with its quarter turns
representing the associated root reflections.

**Proof.** The differential of the cofactor matrix inclusion
identifies the group Lie algebra with the trace-zero matrices,
and differentiating inverse transpose gives negative transpose.
The diagonal Cartan comparison with the identity as the group
projection gives the claimed exponential centralizer. The
prescribed normalized rotations have projected matrix values
given by exponentiation of their normalized compact generators.
The trace-zero matrix classification applies to these rotations
on the actual orthogonal compact subgroup and gives both
assertions and every quarter-turn identity. $\square$

**Proposition.** Both spherical petite assertions hold on the
compact fixed subgroup of the connected symplectic reference
group, for the diagonal Cartan and its prescribed normalized
root rotation family. The Weyl isomorphism identifies the
quarter turns with their root reflections.

**Proof.** The exponential Cartan centralizer is the inverse
image of the diagonal symplectic subgroup. Every member of
the diagonal subgroup is the product of a compact diagonal
sign and an exponential of a diagonal symplectic Lie element.
Both factors lift to the reference group. Hence the Cartan
and compact comparison uses the whole diagonal subgroup.
The compact rotation matrix values are the exponentials of
their normalized Lie generators. Applying the symplectic
compact comparison with the identity as source projection
gives the two spherical assertions and transports the
representatives of all root reflections. $\square$

**Corollary.** Let $Z$ be an abelian central factor with
trivial compact subgroup. In $Z\times G$, take the Cartan
$Z\times A$, the compact group $\{1\}\times K$, and each
rotation $t\mapsto(1,\gamma_\alpha(t))$. Then the spherical
petite classification is equivalent to that for $A,K$ in $G$.
The Weyl comparison projects each prescribed representative
to the original representative.

**Proof.** Projection is a central homomorphism and its compact
restriction is a diffeomorphism for the transported compact charts.
The Cartan of the product is the inverse image of $A$. Projection
takes each rotation and its tangent to the prescribed rotation and
tangent in $K$. The comparison along a central image gives the
assertion and identifies the representative classes. $\square$
