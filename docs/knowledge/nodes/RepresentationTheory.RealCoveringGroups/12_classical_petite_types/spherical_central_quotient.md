---
id: unitary_shimura.spherical_central_quotient
title: Spherical multiplicity under a central quotient
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.compact_multiplicity_weyl_action
- unitary_shimura.compact_component_multiplicity
- unitary_shimura.multiplicity_weyl_action
- unitary_shimura.rank_one_cover_factorization
- unitary_shimura.linear_pseudospherical_criteria
- unitary_shimura.symplectic_matrix_cartan
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 10.9, p. 729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalCentralQuotient
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalPetiteCentralImage
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactComparisonCover
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCOriginalMatrixGraph
  declarations:
  - Langlands.RealCoveringGroups.exists_irreducible_descend_of_central_ker_fixed
  - Langlands.RealCoveringGroups.exists_smooth_descend_level_iff_of_localDiffeomorph
  - Langlands.RealCoveringGroups.sphericalCompactMultiplicityEquiv_of_surjectiveCartan
  - Langlands.RealCoveringGroups.exists_sphericalCompact_descend_of_central_localDiffeomorph
  - Langlands.RealCoveringGroups.sphericalPetiteClassification_iff_of_central_localDiffeomorph
  - Langlands.RealCoveringGroups.exists_sphericalPetiteClassification_iff_of_central_image
  - Langlands.RealCoveringGroups.exists_sphericalPetiteClassification_iff_of_common_central_cover
  - Langlands.RealCoveringGroups.exists_compactLieStructure_comap_subtype_of_clopen
  - Langlands.RealCoveringGroups.exists_compactComparison_lieStructure
  - Langlands.RealCoveringGroups.exists_compactComparison_lieStructure_of_image_eq
verification:
  alignment: pending
---

# Spherical multiplicity under a central quotient

**Lemma.** The kernel of a smooth homomorphism from a connected
finite-dimensional real Lie group is central if the differential is
injective at the identity.

**Proof.** Let $`x`$ belong to the kernel. By covariance of the adjoint
actions and injectivity of the differential, the adjoint action of
$`x`$ is the identity. Conjugation by $`x`$ therefore agrees with the
identity on all exponentials, which generate the connected source.
Thus $`x`$ is central. $`\square`$

**Proposition.** Let $`p:E\to G`$ be a surjective finite covering
homomorphism of Hausdorff topological groups and let $`F:E\to H`$ be a
continuous homomorphism. Let $`A\le G`$ and $`B\le H`$ satisfy
$`p^{-1}(A)=F^{-1}(B)`$. Let $`K\le G`$ be a compact real Lie subgroup
with $`A\cap K`$ finite, and suppose $`K'=F(p^{-1}(K))`$ carries a real
Lie group structure for its inherited topology. Then $`L=p^{-1}(K)`$
is compact and the restrictions $`p:L\to K`$ and $`F:L\to K'`$ are local
diffeomorphisms for the Lie charts pulled back from $`K`$.

**Proof.** Compactness of $`L`$ follows from properness of the finite
covering. The restricted $`p`$ gives the pulled-back Lie charts on $`L`$.
The kernel of the restricted $`F`$ is contained in $`p^{-1}(A\cap K)`$,
which is finite. The restricted $`F`$ is a continuous surjection
from a compact space to a Hausdorff space, so it is a quotient map.
Since its kernel is discrete, it is a covering map. Continuous
homomorphisms of finite-dimensional real Lie groups are smooth.
The smooth finite-covering theorem gives the second local
diffeomorphism. $`\square`$

**Lemma.** If $`C`$ is a clopen subgroup of $`G`$, the intersection
$`K\cap C`$ of a compact Lie subgroup $`K\le G`$ with $`C`$ is a compact
Lie subgroup of $`C`$ with its inherited topology.

**Proof.** The intersection is closed and open in $`K`$. It is compact
and inherits the restricted charts of the open subgroup. Its natural
inclusion into $`C`$ is an embedding, so these charts transport to the
subgroup of $`C`$ with its inherited topology. $`\square`$

**Corollary.** Take the graph of the prescribed symplectic comparison
from [[node:unitary_shimura.symplectic_matrix_cartan]]. Suppose the
original fixed subgroup is compact and its intersection with the
original split torus is finite. On the inverse image of the original
fixed subgroup restricted to the real identity component, the graph
projections to that subgroup and to the standard compact symplectic
subgroup are local diffeomorphisms for their compact Lie structures.

**Proof.** Give the original fixed subgroup its real Lie charts and
restrict them to the real identity component. The orthogonal
symplectic subgroup has the Lie charts of the real fixed subgroup
of conjugation by $`J`$. The compact image and Cartan inverse image
equalities give the hypotheses of the compact projection comparison.
Hence the charts pulled back from the original subgroup make both
projections local diffeomorphisms. $`\square`$

**Proposition.** Let $`p\colon L\to K`$ be a surjective group homomorphism with central kernel. If an irreducible complex representation of $`L`$ has a nonzero vector fixed by the kernel of $`p`$, it factors through an irreducible representation of $`K`$ on the same space.

**Proof.** The fixed space of each element of the kernel is an invariant subspace because the element is central. It contains the given vector, so it is the whole representation. The quotient action is well defined and is irreducible because its invariant subspaces are exactly those of the original action. $`\square`$

**Proposition.** If $`p`$ is a surjective local diffeomorphism of Lie groups and the pullback of a finite-dimensional representation is smooth, the representation is smooth. Its level bound for the images under $`dp`$ of a family of source Lie algebra elements is equivalent to the pullback level bound for that family.

**Proof.** Compose each smooth pullback orbit map with a local smooth inverse of $`p`$ at a preimage of the point in question. The chain rule identifies the orbit differentials on source generators with the target orbit differentials on their images. The corresponding imaginary infinitesimal operators agree on the same vector space and therefore have the same spectra. $`\square`$

**Proposition.** Suppose a homomorphism between compact groups induces compatible maps on compact Cartan intersections and compact normalizers. Suppose the map on Cartan intersections is surjective and the map on Weyl quotients is induced by the map on normalizers. For a representation of the target compact group, the spherical multiplicity of its pullback is the pullback of its spherical multiplicity under the induced Weyl homomorphism.

**Proof.** By surjectivity, a functional is invariant under the source Cartan intersection if and only if it is invariant under the target Cartan intersection. The action of a Weyl element is precomposition by the inverse of a compact normalizer representative. The compatibility of the normalizer and Weyl maps therefore makes the identification of functionals an intertwiner. $`\square`$

**Corollary.** Suppose the maps of the preceding propositions arise from a surjective local diffeomorphism of compact groups with central kernel in the source Cartan intersection. Suppose the induced map on Weyl quotients is an isomorphism. Every irreducible smooth compact representation with a nonzero Cartan-fixed vector descends to an irreducible smooth representation with the same fixed vector, the same level bound for the image generators, and the same spherical multiplicity under the Weyl isomorphism.

**Proof.** The Cartan-fixed vector is fixed by the kernel. Apply the three preceding propositions, and use surjectivity of the Cartan intersection map to check that the vector remains fixed. $`\square`$

**Corollary.** Under the hypotheses of the preceding corollary,
the spherical constituent equality and the individual spherical
multiplicity assertion hold on the source if and only if they
hold on the target, with the compatible Weyl identifications and
target generators given by the images of the source generators
under $`dp`$.

**Proof.** Pullback preserves smoothness, irreducibility, the
Cartan-fixed vectors and the level bound. The preceding corollary
gives descent of every irreducible spherical compact type of the
source with the same data. The comparison of entire multiplicity
spaces is equivariant for the quotient isomorphism. It transports
the constituent classes and preserves irreducibility and
petiteness of the entire multiplicities in both directions. $`\square`$

**Corollary.** Let $`f:G\to G'`$ be a homomorphism with central
kernel and let $`A'`$ be a subgroup of $`G'`$ contained in its image.
Put $`A=f^{-1}(A')`$. Let $`K`$ be a compact Lie subgroup and suppose
that its image $`K'`$ is a compact Lie subgroup and the induced
homomorphism $`K\to K'`$ is a local diffeomorphism. The hypotheses
on the Cartan and normalizer quotient maps in the preceding
corollary then hold. The Weyl quotient isomorphism sends the
class of each representative to the class of its image.

**Proof.** Since $`A'`$ is contained in the image of $`f`$, the
normalizer of $`A`$ is the inverse image of the normalizer of $`A'`$.
Every element of the compact kernel belongs to $`A`$. Every element
of the target compact Cartan intersection lifts to the source
compact subgroup and hence to its Cartan intersection. The same
argument gives surjectivity on the compact normalizers. A source
normalizer element maps into the target Cartan exactly when it
belongs to $`A`$. These statements give the asserted quotient
isomorphism and allow application of the preceding corollary.
$`\square`$

**Corollary.** Let $`f_i:D\to G_i`$ for $`i=1,2`$ be homomorphisms
with central kernels. Let $`A_i\leq f_i(D)`$ with
$`f_1^{-1}(A_1)=f_2^{-1}(A_2)`$, and let $`L\leq D`$ be a compact
Lie subgroup such that each restriction to its compact image is
a local diffeomorphism. For the images of the same Lie generators
of $`L`$, both spherical petite assertions hold on one image if
and only if they hold on the other, under the quotient isomorphism
that identifies the two images of each common normalizer representative.

**Proof.** Apply the preceding corollary to each homomorphism.
The source Cartan, compact subgroup, and Lie generators coincide
in the two applications. Composition of the two quotient
isomorphisms through the common source gives the asserted
identification and the equivalence of the two assertions. $`\square`$

The earlier Lean edition contains supporting arguments in [`TypeCOriginalCompactComparison.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeCOriginalCompactComparison.lean#L40).

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/12_classical_petite_types/spherical_central_quotient.md) includes supplementary proofs for this entry.
