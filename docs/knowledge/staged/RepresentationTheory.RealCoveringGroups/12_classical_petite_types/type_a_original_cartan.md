---
id: unitary_shimura.type_a_original_cartan
title: The original split Cartan in trace-zero coordinates
kind: theorem
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_a_diagonal_lie_cartan
- unitary_shimura.type_a_matrix_diagonal_cartan
- unitary_shimura.type_a_compact_weyl
- unitary_shimura.special_linear_cofactor_chart
- unitary_shimura.linear_pseudospherical_criteria
- unitary_shimura.type_a_compact_cayley_atlas
- unitary_shimura.spherical_central_quotient
- unitary_shimura.normalized_root_homomorphisms
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 10.9, p. 729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAMatrixCentralRadical
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAMatrixDiagonalCartan
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SpecialLinearConnected
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOriginalMatrixGraph
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOriginalGraphCartan
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOriginalCompactComparison
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOriginalRootGenerators
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOrderedRootBase
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeADiagonalOrderedRootBase
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeADiagonalRootCoordinates
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactCayleyPlaneRotations
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAReferenceSphericalPetite
  declarations:
  - Langlands.RealCoveringGroups.isKilling_typeASpecialLinear
  - Langlands.RealCoveringGroups.isTriangularizable_typeADiagonalLieCartan
  - Langlands.RealCoveringGroups.connectedSpace_realSpecialLinearGroup
  - Langlands.RealCoveringGroups.exists_specialLinearMatrixGraph_of_lieEquiv
  - Langlands.RealCoveringGroups.exists_typeASpecialLinearGraph_on_originalIdentityComponent
  - Langlands.RealCoveringGroups.mem_specialLinearDiagonalCartan_iff_commutes_diagonal_lie
  - Langlands.RealCoveringGroups.specialLinearMatrixHom_conjugation_eq_adjoint
  - Langlands.RealCoveringGroups.specialLinearGraph_comap_diagonal_eq_comap_expCentralizer
  - Langlands.RealCoveringGroups.typeAOriginalSpecialLinearGraph_comap_cartan
  - Langlands.RealCoveringGroups.contMDiff_typeACompactCayley_entry
  - Langlands.RealCoveringGroups.contMDiff_typeACompactCayley_subtype
  - Langlands.RealCoveringGroups.exists_typeAOriginalCompactComparison_lieStructure
  - Langlands.RealCoveringGroups.typeANormalizedRootGenerator_eq_signed_pair
  - Langlands.RealCoveringGroups.exists_typeANormalizedRootGenerator_eq_signed_pair
  - Langlands.RealCoveringGroups.exists_typeABase_of_ordered_root_differences
  - Langlands.RealCoveringGroups.exists_typeADiagonalCartanIn_ordered_root_base
  - Langlands.RealCoveringGroups.exists_typeADiagonalCartanIn_based_typeA
  - Langlands.RealCoveringGroups.typeADiagonalCartanIn_weylEquiv_swap
  - Langlands.RealCoveringGroups.typeADiagonalCartanIn_coroot_matrix
  - Langlands.RealCoveringGroups.exists_typeACompactCayleyPlaneRotation_from_differential
  - Langlands.RealCoveringGroups.typeACompactCayleyRotation_eq_or_reverse_of_matrixExp
  - Langlands.RealCoveringGroups.exists_typeACompactNormalizer_signedQuarter
  - Langlands.RealCoveringGroups.exists_typeA_sphericalPetite_of_matrix_exponential
verification:
  alignment: pending
---

# The original split Cartan in trace-zero coordinates

Write $`\mathfrak{sl}_r(\mathbb R)`$ for the trace-zero real matrix Lie
algebra and $`\mathfrak d`$ for its diagonal subalgebra.

**Lemma.** The adjoint action of $`\mathfrak d`$ on
$`\mathfrak{sl}_r(\mathbb R)`$ is triangularizable over $`\mathbb R`$.

**Proof.** If $`H=\mathrm{diag}(h_1,\ldots,h_r)`$, then
$`[H,E_{ij}]=(h_i-h_j)E_{ij}`$. The elementary matrices form an
eigenbasis in the full matrix algebra. The trace-zero subspace is
stable because the trace of every commutator is zero. Restriction
to this subspace preserves triangularizability. $`\square`$

**Lemma.** In dimension $`n+1`$, the differences of successive
diagonal entries give an ordered base of the root system of
$`\mathfrak d`$.

**Proof.** For each $`i`$ from $`1`$ to $`n`$, take the trace-zero
diagonal matrix with diagonal vector equal to the characteristic
function of the first $`i`$ positions minus its mean. The $`j`$th
adjacent difference on this matrix is $`\delta_{ij}`$. Hence the
adjacent roots are linearly independent. Every root is a difference
of two diagonal entries. Such a difference or its negative is a
sum of consecutive adjacent roots, so the adjacent roots form a
base with the asserted indexing. $`\square`$

**Lemma.** The coroot of the difference of the diagonal entries
in distinct positions $`p,q`$ is $`E_{pp}-E_{qq}`$.

**Proof.** The two opposite root spaces contain $`E_{pq}`$ and
$`E_{qp}`$ respectively, and their bracket is $`E_{pp}-E_{qq}`$.
The root takes value two on this bracket. The characterization
of the coroot as the unique element of its coroot space with
root value two proves the claim. $`\square`$

**Corollary.** In the specified order, the Cartan matrix of these
simple roots has diagonal entries two, entries minus one for
neighboring indices, and entries zero otherwise.

**Proof.** Evaluate each difference of successive diagonal
entries on the diagonal coroot for the other index. The two
positions agree on the diagonal and are disjoint for indices
whose distance exceeds one. Neighboring indices have one
position in common, which contributes minus one. $`\square`$

**Proposition.** The Weyl group identification that sends each
adjacent transposition to the corresponding simple reflection
sends the transposition of any two distinct positions to the
reflection associated with their difference of coordinates.

**Proof.** By the coroot formula, a simple reflection exchanges
the corresponding pair of adjacent coordinate functionals and
fixes the others. Since adjacent transpositions generate the
symmetric group, the Weyl group identification acts on the
coordinate functionals by the corresponding permutations.
The coroot formula for the difference of any two coordinates
gives the transposition of those functionals. All roots are
differences of these functionals, and the Weyl action on their
span is faithful. The two Weyl group elements therefore agree.
$`\square`$

**Corollary.** Either orientation of a standard compact
coordinate-plane rotation has the prescribed reflection class
at a quarter turn.

**Proof.** Reversing the parameter inverts the quarter turn in
the compact group. In the Weyl quotient the standard quarter
turn represents the coordinate transposition, which equals
its inverse. $`\square`$

**Proposition.** Suppose the projected compact root curves have
the matrix exponentials of the prescribed original normalized
generators. Then the spherical petite classification and the
individual multiplicity assertions hold on the matrix compact
group for the Weyl identification given by their quarter turns.

**Proof.** Choose the coordinate planes of the simple roots in
the specified order and a plane for each other root. Each projected
exponential agrees with its standard plane curve up to the
orientation. Reversing the corresponding tangent vectors preserves
both spherical petite assertions. Each projected quarter turn
represents the transposition of its two coordinates. The Weyl
identification for the ordered simple roots sends this
transposition to the prescribed root reflection. $`\square`$

**Theorem.** For an original split linear group with Lie algebra
$`\mathfrak{sl}_{n+2}(\mathbb R)`$, the two petite assertions of
[Lemma 10.9](https://doi.org/10.1090/S0894-0347-06-00530-3) hold with the original reflection representatives.

**Proof.** Lift the generator of each prescribed rotation to the
common graph. Its exponential projects to the prescribed curve
by uniqueness and to the matrix exponential by naturality.
The projections over the compact subgroups are local
diffeomorphisms. The projected matrix curve is smooth, so the
continuous lift is smooth by composing locally with the inverse
of the matrix projection. The inverse images of the split Cartans
coincide. The resulting compact normalizer quotient isomorphism
transports the spherical classification and each quarter-turn
representative. The compact component comparison gives the
classification on the full original compact subgroup. Finally,
twisting by the extension of the prescribed pseudospherical
character preserves the level condition and identifies the entire
multiplicity representations. $`\square`$

**Proposition.** Let $`G`$ be a smooth geometrically connected affine
real algebraic group with a prescribed Cartan involution $`\theta`$
whose real form is compact. Suppose the real Lie algebra
$`\mathfrak g`$ of $`G`$ is isomorphic to $`\mathfrak{sl}_r(\mathbb R)`$.
Let $`\mathfrak a`$ be an abelian real splitting Cartan in $`\mathfrak g`$
on which $`d\theta`$ acts by minus the identity. There exists a real
Lie algebra isomorphism $`d:\mathfrak g\to\mathfrak{sl}_r(\mathbb R)`$
such that $`d(\mathfrak a)=\mathfrak d`$ and
$`d(d\theta(X))=-d(X)^{\mathsf T}`$ for every $`X`$.

**Proof.** Negative transpose is an involutive Lie automorphism
of the trace-zero matrices and is minus the identity on
$`\mathfrak d`$. Faithful matrix inclusion gives positivity of the
Cartan form on the derived Lie algebra. The preceding lemma and
the Cartan property of $`\mathfrak d`$ give the hypotheses of the
simultaneous Cartan comparison. Invert the resulting equivalence
from $`\mathfrak{sl}_r(\mathbb R)`$ to $`\mathfrak g`$. $`\square`$

**Lemma.** If $`r\geq2`$, then $`\mathrm{SL}_r(\mathbb R)`$
is connected in the topology inherited from the matrix algebra.

**Proof.** For $`i\ne j`$, put $`T_{ij}(t)=1+tE_{ij}`$.
The curve $`t\mapsto T_{ij}(t)`$ is continuous and
$`T_{ij}(0)=1`$. Hence every transvection belongs to the identity
component. For $`c\ne0`$, the diagonal matrix with entries $`c,c^{-1}`$
in positions $`i,j`$ and $`1`$ elsewhere is
$`T_{ij}(c-1)T_{ji}(1)T_{ij}(c^{-1}-1)T_{ji}(-c)`$.
The transvection decomposition generates the special linear group
from these matrices. The identity component is a subgroup, so it
is the whole group. $`\square`$

**Proposition.** Let $`H`$ be a connected finite-dimensional real
Lie group, let $`r\geq2`$, and let
$`d:\mathrm{Lie}(H)\to\mathfrak{sl}_r(\mathbb R)`$ be a
Lie algebra isomorphism. The connected graph integrating $`d`$
using the cofactor Lie charts has covering projections
$`p`$ to $`H`$ and $`F`$ to $`\mathrm{SL}_r(\mathbb R)`$.
The kernel of $`p`$ is finite and central. On the Lie algebra
of the graph one has $`F(\exp X)=\exp(d(dp(X)))`$ in the matrix
algebra.

**Proof.** The cofactor differential identifies the Lie algebra
of the target with the trace-zero matrices. The connected graph
covering theorem applies to the composite of $`d`$ with the inverse
of that identification. The two projections jointly distinguish
points. Therefore $`F`$ embeds $`\ker p`$ into the center of the
special linear group, since $`F`$ is surjective and $`\ker p`$ is
central. This center is finite because it identifies with the real
$`r`$-th roots of unity. Naturality of the exponential, first under
$`F`$ and then under matrix inclusion into the matrix units,
gives the stated formula. $`\square`$

**Corollary.** For the original group in the simultaneous Cartan
comparison, assume $`r\geq2`$. There is a common graph with covering
projections to its real identity component and to the standard
special linear group. For every $`X\in\mathfrak g`$, there is
a generator on the graph whose exponential line projects to
$`t\mapsto\exp(tX)`$ and $`t\mapsto\exp(t d(X))`$ respectively.

**Proof.** The real identity component is open, and its inclusion
induces an isomorphism on Lie algebras. Compose that isomorphism
with $`d`$ before applying the graph proposition. The source covering
has invertible differential, so every $`X`$ lifts. Naturality under
the source projection followed by the original inclusion gives
the first exponential formula. The proposition gives the second.
$`\square`$

**Proposition.** The centralizer of $`\mathfrak d`$ in
$`\mathrm{SL}_r(\mathbb R)`$ is the determinant-one diagonal
subgroup. In the common graph, the inverse image of that subgroup
equals the inverse image of the centralizer of the exponentials
of $`\mathfrak a`$ in the original group.

**Proof.** For $`i\ne j`$, a matrix commuting with $`E_{ii}-E_{jj}`$
has its $`(i,j)`$ entry equal to zero. Conversely, two diagonal
matrices commute. The covariance of the Lie differentials of the
graph projections identifies the two pointwise adjoint stabilizers
of the prescribed Lie Cartans. An element fixes $`X`$ under the
adjoint action exactly when it commutes with $`\exp(tX)`$ for every
$`t\in\mathbb R`$. This gives the asserted equality of inverse images.
$`\square`$

**Corollary.** If the original splitting Cartan is the Lie algebra
of the given split maximal torus, the inverse images of the two
split Cartan subgroups on the graph are equal.

**Proof.** The original split-torus centralizer theorem identifies
the centralizer of the Cartan exponentials with the given split
torus. Apply the preceding proposition. $`\square`$

**Lemma.** Let $`U\in\mathrm{SL}_r(\mathbb R)`$ for $`r\geq1`$.
If $`\mathrm{Ad}(U)`$ commutes with transpose on
$`\mathfrak{sl}_r(\mathbb R)`$, then $`U^{\mathsf T}U=1`$.

**Proof.** The commutation identity gives
$`U^{\mathsf T}U X^{\mathsf T}=X^{\mathsf T}U^{\mathsf T}U`$
for every trace-zero $`X`$. Applying this to off-diagonal matrix units
shows that the Gram matrix $`U^{\mathsf T}U`$ is scalar. Its diagonal
entries are nonnegative sums of squares and its determinant is one.
Thus its scalar is the unique nonnegative real $`r`$-th root of one.
$`\square`$

**Proposition.** Let $`p`$ and $`F`$ be the projections of the common
graph, and let $`K`$ be the fixed subgroup of the original Cartan
involution. Write $`K_0`$ for its intersection with the original
real identity component. Then $`F(p^{-1}(K_0))`$ is the special
orthogonal subgroup of the standard special linear group.

**Proof.** The adjoint action of an element of $`K_0`$ commutes
with the involution differential. Under the compatible matrix
realization it commutes with transpose on the trace-zero Lie
algebra, so the preceding lemma gives the forward inclusion.
The special orthogonal group is connected and its Lie exponentials
generate it. Under matrix inclusion their generators are
skew-symmetric trace-zero matrices. Such a generator lifts to
an original tangent fixed by the involution differential. Its
lifted exponential projects to the original fixed subgroup and
to the prescribed compact matrix exponential. Thus the image
contains every such exponential and hence the whole compact
matrix subgroup. $`\square`$

**Corollary.** Suppose $`K`$ is compact with its compatible Lie
charts and its intersection with the original split Cartan is
finite. The two compact projections from $`p^{-1}(K_0)`$ are local
diffeomorphisms in the restricted original atlas and the matrix
Cayley atlas.

**Proof.** Since the real identity component is open and closed,
$`K_0`$ carries the restricted compact charts. In the matrix Cayley
atlas, the entries are smooth by comparison with the usual
special orthogonal group. They also give smoothness of inclusion
into the cofactor atlas on the special linear group. The inverse
images of the split Cartans coincide, and the compact Cartan
intersection on the original identity component embeds into
the original finite intersection. Apply the compact common cover
comparison. $`\square`$

**Proposition.** In the prescribed diagonal trace-zero
realization, the normalized compact generator of the root
with functional $`H\mapsto H_{pp}-H_{qq}`$ is
$`c(E_{pq}-E_{qp})`$ for some $`c\in\lbrace1,-1\rbrace`$.

**Proof.** A diagonal direction $`E_{pp}-E_{qq}`$ acts with
eigenvalue two on the upper generator, so the upper generator
belongs to $`\mathbb R E_{pq}`$. Negative transpose then makes
the lower generator its transpose. Write the upper generator
as $`cE_{pq}`$ with $`c\ne0`$. The bracket of the two generators is
$`c^2(E_{pp}-E_{qq})`$. The relation between this bracket and
the upper generator forces $`c^2=1`$. The compact generator is
the difference of the upper and lower generators. $`\square`$

The following proofs are preserved in the earlier Lean edition.

- [`SpecialLinearMatrixOrthogonality.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/SpecialLinearMatrixOrthogonality.lean#L23)
- [`TypeAOriginalCompactImage.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeAOriginalCompactImage.lean)
- [`TypeAOriginalFullPetite.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeAOriginalFullPetite.lean#L45)
- [`TypeAOriginalFullSphericalPetite.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeAOriginalFullSphericalPetite.lean#L46)
- [`TypeAOriginalSphericalGraph.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeAOriginalSphericalGraph.lean#L53)
