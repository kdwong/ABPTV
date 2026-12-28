---
id: unitary_shimura.compact_component_multiplicity
title: Spherical multiplicity and the compact identity component
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.compact_multiplicity_weyl_action
- unitary_shimura.linear_pseudospherical_criteria
- unitary_shimura.cocharacter_conjugation
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 10.9, p. 729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.CompactComponentMultiplicity
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactComponentSphericalPetite
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactIdentitySphericalPetite
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactIdentityImageAtlas
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalPetiteMultiplicityTransfer
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalPetiteSignedGenerators
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSphericalComponentGeometry
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ComponentCartanNormalizer
  - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.NormalizerQuotientImage
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactLieGroupImage
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanFiniteness
  declarations:
  - Langlands.RealCoveringGroups.compactCartan_mul_identityComponent_of_meets_components
  - Langlands.RealCoveringGroups.compactComponentNormalizerQuotientMap
  - Langlands.RealCoveringGroups.compactComponentNormalizerQuotientEquiv
  - Langlands.RealCoveringGroups.trivial_comp_cartan_inclusion
  - Langlands.RealCoveringGroups.sphericalCompactMultiplicityRestriction
  - Langlands.RealCoveringGroups.sphericalCompactMultiplicityRestriction_injective
  - Langlands.RealCoveringGroups.sphericalCompactMultiplicityRestrictionEquiv
  - Langlands.RealCoveringGroups.exists_sphericalPetiteRestriction_equiv_of_irreducible
  - Langlands.RealCoveringGroups.normalizer_comap_subtype_eq_of_component_centralizer
  - Langlands.RealCoveringGroups.centralizer_componentIn_original_splitTorus
  - Langlands.RealCoveringGroups.exists_normalizerQuotientEquiv_map_of_comap
  - Langlands.RealCoveringGroups.exists_sphericalCompactMultiplicityEquiv_of_image
  - Langlands.RealCoveringGroups.exists_compactIdentityImage_atlas
  - Langlands.RealCoveringGroups.SphericalPetiteClassification
  - Langlands.RealCoveringGroups.sphericalPetiteClassification_iff_of_signed_generators
  - Langlands.RealCoveringGroups.sphericalPetite_iff_and_individual_of_multiplicityEquivalences
  - Langlands.RealCoveringGroups.sphericalPetite_iff_and_individual_of_compact_components
  - Langlands.RealCoveringGroups.sphericalPetite_iff_and_individual_of_compact_image
  - Langlands.RealCoveringGroups.exists_sphericalPetite_full_of_compact_identity_image
  - Langlands.RealCoveringGroups.original_spherical_component_geometry
  - Langlands.RealCoveringGroups.exists_lieGroup_chartedSpace_of_compact_mulEquiv
  - Langlands.RealCoveringGroups.compact_inter_original_splitTorus_finite_and_sq_eq_one
verification:
  alignment: pending
---

# Spherical multiplicity and the compact identity component

**Lemma.** Reversing any of the normalized compact root generators
preserves the two spherical petite assertions for a fixed Weyl
group identification.

**Proof.** Replacing a generator by its negative negates each
eigenvalue of its differential in a finite-dimensional compact
representation. The bound on the absolute values is preserved.
The compact Cartan and normalizer act in the same way, so the set
of spherical petite compact types and their Weyl multiplicities
are preserved. $`\square`$

**Lemma.** Let $`G`$ be a topological group and let $`A,H`$ be subgroups.
Write $`A^\circ`$ for the identity component of $`A`$ in its subspace
topology. Suppose that $`A^\circ\subseteq H`$ and that
$`C_G(A^\circ)=A`$, where $`C_G`$ denotes the centralizer in $`G`$. Then
$`N_H(A\cap H)=N_G(A)\cap H`$.

**Proof.** The identity component of $`A\cap H`$ is $`A^\circ`$ by
connectedness and the two inclusions $`A^\circ\subseteq A\cap H \subseteq A`$. If an element of $`H`$ normalizes $`A\cap H`$,
its conjugation and inverse conjugation preserve $`A^\circ`$.
They preserve its centralizer and hence normalize $`A`$.
Conversely, an element of $`H`$ normalizing $`A`$ normalizes
$`A\cap H`$. $`\square`$

**Corollary.** Let $`A`$ be the real points of the original split torus,
and suppose that the differential of its inclusion has image the
prescribed split Lie Cartan. Then $`C_G(A^\circ)=A`$. In particular, if
$`C`$ is the real identity component, then $`N_C(A\cap C)=N_G(A)\cap C`$.

**Proof.** For a vector in the split Lie Cartan choose a lift along
the differential of the split torus inclusion. The images of the
exponentials of the real scalar multiples of the lift form a path
in $`A`$, from the identity to the prescribed Cartan exponential.
Thus every split Cartan exponential lies in $`A^\circ`$. Their common
centralizer is $`A`$ by the
[[node:unitary_shimura.cocharacter_conjugation|split Cartan centralizer theorem]].
Since $`A`$ is abelian, $`A`$ centralizes $`A^\circ`$. The lemma applies
because $`A^\circ\subseteq C`$. $`\square`$

**Proposition.** Let $`G`$ be a group and let $`A`$, $`K`$, and $`H`$ be subgroups
with $`H\leq K`$. Put $`M=A\cap K`$ and suppose $`K=MH`$. For $`L=H,K`$, write
$`W_L=(L\cap N_G(A))/(A\cap L)`$, where $`N_G(A)`$ denotes the normalizer of
$`A`$ in $`G`$. Inclusion induces an isomorphism $`W_H\simeq W_K`$.

Let $`V`$ be an irreducible complex representation of $`K`$, and let
$`i:E\to V`$ be a nonzero intertwiner for $`H`$. Precomposition with $`i`$
gives an injective $`W_H`$-intertwiner

$$
\mathrm{Hom}_{M}(V,\mathbb C)\longrightarrow
\mathrm{Hom}_{M\cap H}(E,\mathbb C).
$$

The complex line carries the trivial action, and the action on each
multiplicity space is the spherical specialization of (10.6).
If the source is nonzero and the target is irreducible, this intertwiner
is an isomorphism. In that case the spherical multiplicity space for $`V`$
is irreducible for $`W_K`$.

**Proof.** The kernel of the map of normalizer quotients is trivial
because an element of $`H\cap N_G(A)`$ that belongs to $`A\cap K`$ already
belongs to $`A\cap H`$. For any $`n\in K\cap N_G(A)`$ write $`n=mh`$ with
$`m\in M`$ and $`h\in H`$. Since $`m`$ normalizes $`A`$, so does $`h`$. The elements
$`n`$ and $`h`$ represent the same class, which proves surjectivity.

Precomposition with $`i`$ intertwines the normalizer actions because
$`i`$ intertwines the action of every element of $`H`$. Let $`f`$ be an
$`M`$-invariant functional with $`f\circ i=0`$. For $`k=mh\in K`$ and $`u\in E`$,
invariance and equivariance give $`f(ki(u))=f(i(hu))=0`$. The common kernel
of the functionals $`v\mapsto f(kv)`$ for $`k\in K`$ is $`K`$-invariant and
contains the nonzero image of $`i`$. Irreducibility implies that this
common kernel is $`V`$. Taking $`k=1`$ gives $`f=0`$. A nonzero intertwiner
into an irreducible representation is surjective. The last conclusion
follows from the isomorphism of the normalizer quotients. $`\square`$

**Corollary.** Suppose $`G`$ is a topological group, $`M`$ meets every
connected component of $`G`$, and the inclusion of $`K`$ into $`G`$ identifies
$`K^\circ`$ with $`K\cap G^\circ`$. Then the proposition applies with
$`H=K^\circ`$.

**Proof.** Given $`k\in K`$, choose $`m\in M`$ in the connected component
of $`k`$ in $`G`$. Then $`m^{-1}k`$ belongs to $`K\cap G^\circ=K^\circ`$.
$`\square`$

**Corollary.** Let $`C`$ be the real identity component and let
$`K^\circ`$ be the compact identity component. Suppose that the
normalizer of $`A\cap C`$ in $`C`$ is the restriction of the ambient
normalizer of $`A`$, that $`K\cap C=K^\circ`$, and that $`A\cap K`$
meets every real component. Then inclusion gives an isomorphism
from the compact normalizer quotient computed in $`C`$ with
$`K^\circ`$ to the full compact normalizer quotient computed in $`G`$
with $`K`$.

**Proof.** The inclusion of $`C`$ identifies the normalizer in
$`K^\circ`$ and its Cartan intersection with their corresponding
subgroups in $`G`$. Their quotient isomorphism is induced by
inclusion. For each $`k\in K`$, choose $`m\in A\cap K`$ in the real
component of $`k`$. Then $`m^{-1}k\in K\cap C=K^\circ`$.
The compact quotient comparison for $`K=(A\cap K)K^\circ`$
gives the asserted isomorphism. Both maps take the class of a
representative to the class of its image. Thus an identification
of the first quotient with a Weyl group extends to the full
quotient with the same values on these representatives. $`\square`$

**Lemma.** Let $`K`$ be a compact Lie group and let $`j`$ be a continuous
injective homomorphism from $`K`$ into a Hausdorff topological group.
The image $`j(K)`$ admits a Lie group structure for its subspace
topology under which the group isomorphism from $`K`$ is a
diffeomorphism. A surjective local diffeomorphism from $`K`$ to a
Lie group with central kernel gives a surjective local
diffeomorphism from $`j(K)`$ with central kernel.

**Proof.** The continuous bijection from $`K`$ to its image is a
homeomorphism by compactness and the Hausdorff property. Take on
the image the charts of $`K`$ precomposed with the inverse
homeomorphism. They have the same transition maps as the original
charts. Multiplication and inversion are smooth in the transported
charts, and the homeomorphism is smooth in both directions.
Precomposing the given local diffeomorphism with its inverse
preserves the local diffeomorphism property and transports its
kernel by the group isomorphism. $`\square`$

**Corollary.** Let $`K`$ be a compact Lie subgroup of a Hausdorff
topological group $`G`$, and let $`H`$ be the image of $`K^\circ`$ in $`G`$.
The subgroup of $`K`$ consisting of elements whose image lies in $`H`$
is open and normal. Its restricted atlas induces a Lie group atlas
on $`H`$ for which the comparison in both directions and the inclusion
$`H\hookrightarrow K`$ are smooth.

**Proof.** The subgroup is $`K^\circ`$ by injectivity of the
inclusion into $`G`$. It is open by local connectedness and normal
by invariance under conjugation. Apply the compact image
proposition to its canonical isomorphism with $`H`$. The
inclusion into $`K`$ is the composition of the inverse
comparison and the smooth inclusion of the open subgroup.
$`\square`$

**Lemma.** The real points of a closed split torus meet any compact
subgroup in a finite group consisting of elements of square one.

**Proof.** The inclusion of the torus on real points is a closed
embedding. The inverse image of the compact subgroup is therefore
compact. In split coordinates, its projections to $`\mathbb R^\times`$
are compact subgroups, so each projection lies in $`\lbrace1,-1\rbrace`$.
The inverse image is finite and its image is the stated intersection.
$`\square`$

**Proposition.** In the situation $`K=(A\cap K)H`$, suppose $`H`$ and $`K`$
are compact Hausdorff Lie groups with smooth inclusion. Assume that
$`A\cap K`$ is finite and that the prescribed compact root curves of
$`K`$ are the images of smooth based curves in $`H`$. Define the level
bounds on both groups by the respective tangents. If every
irreducible spherical petite type of $`H`$ has irreducible spherical
multiplicity, then for every irreducible spherical petite type $`V`$
of $`K`$ there exists an irreducible spherical petite summand $`S`$ of
$`V|_H`$. Under $`W_H\simeq W_K`$, the whole spherical multiplicity of
$`V`$ is isomorphic to the spherical multiplicity of $`S`$.

**Proof.** Finiteness of $`A\cap K`$ identifies existence of a
nonzero invariant vector with existence of a nonzero invariant
functional by averaging. Restrict such a functional to an
irreducible summand of $`V|_H`$ on which it is nonzero. This summand
is smooth and inherits the level bound by differentiating the
intertwining relation along each prescribed curve. Since $`A\cap H`$
is also finite, its nonzero invariant functional gives a nonzero
invariant vector. The summand is therefore spherical petite.
Restriction of functionals gives the asserted isomorphism by the
preceding normalizer comparison and the assumed irreducibility.
$`\square`$

**Proposition.** Let $`f:E\to G`$ be a homomorphism, let $`A\leq G`$,
and let $`L\leq E`$. Put $`B=f^{-1}(A)`$ and $`H=f(L)`$. Suppose that
$`N_E(B)=f^{-1}(N_G(A))`$. Then $`f`$ induces an isomorphism

$$
(L\cap N_E(B))/(L\cap B)\space simeq\space(H\cap N_G(A))/(H\cap A).
$$

For every complex representation $`V`$ of $`H`$, this isomorphism
identifies the spherical multiplicity of $`V`$ with that of its
pullback along $`f|_L`$.

**Proof.** The hypothesis maps the normalizer in $`L`$ onto the
normalizer in $`H`$. The inverse image of the denominator is the
denominator on the left, so the quotient map is an isomorphism.
Moreover, $`f`$ maps $`L\cap B`$ onto $`H\cap A`$. A linear functional
on $`V`$ is therefore invariant under one Cartan intersection if
and only if it is invariant under the other. The formula on
normalizer representatives gives equivariance. $`\square`$

**Corollary.** In the image comparison, suppose $`f`$ is injective
and $`f|_L:L\to H`$ is a diffeomorphism of compact Lie groups carrying
the prescribed curves to the prescribed curves. Then both spherical
assertions pass from $`L`$ to $`H`$ along the quotient isomorphism.

**Proof.** Pullback in either direction transports each prescribed
tangent, preserving the level. The isomorphism of the Cartan
intersections preserves spherical vectors. The image comparison
identifies the whole multiplicity representations, so the two-sided
transfer applies. $`\square`$

**Proposition.** Suppose two compact groups with Cartan intersections
and prescribed root generators have identified Weyl quotients. Assume
that every spherical petite type of either group has the whole
spherical multiplicity of some spherical petite type of the other.
Under this identification the two groups have the same irreducible
Weyl constituent classes. If every whole spherical petite
multiplicity on one side is irreducible and petite, the same holds
on the other side.

**Proof.** Transport an injective Weyl intertwiner along the
isomorphism of the whole multiplicities to obtain the corresponding
constituent on the other side. The inverse identification gives
the reverse implication. Irreducibility and absence of the sign
representation on each adjacent rank-two subgroup are invariant
under the isomorphism. $`\square`$

**Corollary.** Suppose $`H`$ is open and normal in $`K`$, $`M=A\cap K`$
is finite, and $`K=MH`$. Suppose also that the prescribed compact
root curves lie in $`H`$, with conjugation by each $`m\in M`$ preserving
each curve up to parameter reversal. If the two spherical assertions
hold for $`H`$, they hold for $`K`$ under the isomorphism $`W_H\simeq W_K`$.

**Proof.** The restriction proposition gives the correspondence of
whole multiplicities from $`K`$ to $`H`$. In the reverse direction
the coinduction proposition realizes each whole multiplicity of
$`H`$ in an irreducible spherical petite type of $`K`$. The preceding
proposition applies to these two correspondences. $`\square`$


**Corollary.** Suppose that $`K^\circ`$ is realized as a subgroup
$`L`$ of a subgroup $`C\leq G`$, with its prescribed curves having the
original ambient values. Suppose the normalizer of the split Cartan
in $`C`$ is the restriction of its normalizer in $`G`$. Assume also the
compact-component factorization and signed conjugation hypotheses
above. Then both spherical assertions on $`L`$ imply those on $`K`$,
with the quotient comparison specified by the ambient values of
normalizer representatives.

**Proof.** The images of $`L`$ and $`K^\circ`$ in $`G`$ agree. The comparison
from $`L`$ to this image is a continuous isomorphism of compact groups.
Its inverse is continuous by compactness and the Hausdorff property.
Both maps are smooth by automatic smoothness of continuous Lie group
homomorphisms. The image comparison transfers both assertions and
the compact-component comparison then gives them on $`K`$. Each
comparison carries a normalizer representative to one with the same
ambient value, as does their composite. $`\square`$

The earlier Lean edition contains supporting arguments in [`OriginalCompactComponentQuotient.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalCompactComponentQuotient.lean).

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/10_weyl_actions/compact_component_multiplicity.md) includes supplementary proofs for this entry.
