---
id: unitary_shimura.pseudospherical_normalizer_transitivity
title: Complex real-form-normalizer transitivity of genuine pseudospherical types
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.pseudospherical_extension
- unitary_shimura.pseudospherical_types
- unitary_shimura.root_endpoint_and_weyl_comparisons
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 5.4, p. 718
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPseudosphericalNormalizerTransitivity
  declarations:
  - Langlands.RealCoveringGroups.existsUnique_original_cover_lift_of_complex_normalizer
  - Langlands.RealCoveringGroups.exists_original_pseudospherical_normalizer_transitivity
verification:
  alignment: aligned
generality:
  reviewed: true
  prompt: Does the statement retain the original normalizer, covering group, and both subgroups of Lemma 5.4?
  verdict: The proof constructs the compatible split Cartan from the given Borel, realizes the signs in its complex points, and proves transitivity through the restrictions of conjugation lifts on the given cover.
---

# Complex real-form-normalizer transitivity of genuine pseudospherical types

Retain the original split algebraically simply connected almost-simple real
algebraic group, given geometric Borel, algebraic involution with compact
real form, and connected nontrivial double cover $`p:E\to G(\mathbb R)`$.
Write $`\iota:G(\mathbb R)\to G(\mathbb C)`$ for the actual scalar-extension
map on points. The complex real-form normalizer is the existing subgroup
$`N_{G(\mathbb C)}(\iota(G(\mathbb R)))`$.

**Lemma.** This complex normalizer acts
transitively on the isomorphism classes of irreducible genuine
pseudospherical representations of the original covering Cartan and
compact subgroups.

The Lean theorem states transitivity by witnesses. An actual complex point
$`g`$ and a continuous group automorphism $`\alpha`$ of the same $`E`$
satisfy

$$
\iota(p(\alpha(x)))=g\iota(p(x))g^{-1}.
$$

The displayed automorphisms of the original Cartan and compact preimages
are restrictions of this lift, and pulling back the first representation
through the restriction gives a representation isomorphic to the second.
Thus no substitute action or convenient normalizer is defined. The
subgroup-preserving witnesses implement the action on the fixed original
subgroups, rather than implicitly changing their carriers.

**Proof of the original assertion.** Write $`T`$ for the split maximal
torus with $`T(\mathbb R)=B\cap\theta B`$, and let $`\Delta`$ be the
simple roots determined by $`B`$. Then $`M=T(\mathbb R)[2]`$. Since
the group is algebraically simply connected, the simple coroots form a
basis of the cocharacter lattice. It follows that the elements
$`m_\alpha=\alpha^\vee(-1)`$, for $`\alpha\in\Delta`$, generate
$`M`$. Write $`\widetilde m_\alpha`$ for the endpoint at $`\pi`$ of
the normalized lifted rotation for $`\alpha`$ and $`z`$ for the
nonidentity element of $`\ker p`$.

Let $`\delta_1`$ and $`\delta_2`$ be genuine irreducible
pseudospherical representations of $`\widetilde M`$, with central
characters $`\chi_1`$ and $`\chi_2`$. The ratio $`\chi_2/\chi_1`$
is trivial on $`z`$ and thus defines a character of
$`p(Z(\widetilde M))`$. Since $`\mathbb C^\times`$ is divisible, this
character extends to $`M`$. Choose such an extension
$`\xi:M\to\mathbb C^\times`$. The group $`M`$ has exponent
dividing two, so $`\xi`$ takes values in $`\lbrace1,-1\rbrace`$. If
$`\widetilde m_\alpha^2=1`$, then $`\widetilde m_\alpha`$ is central
by the [[node:unitary_shimura.root_endpoint_and_weyl_comparisons|coroot endpoint comparison]].
Its action in either representation is diagonalizable
with eigenvalues in $`\lbrace1,-1\rbrace`$, and pseudosphericity excludes $`-1`$.
In this case $`\xi(m_\alpha)=1`$.

The homomorphism $`T(\mathbb C)\to(\mathbb C^\times)^\Delta`$
whose coordinates are the simple roots is surjective. Indeed, the
simple roots span a subgroup of finite index in the character lattice,
so this homomorphism is an isogeny of complex tori. Choose
$`t\in T(\mathbb C)`$ such that $`\alpha(t)=\xi(m_\alpha)`$ for
every $`\alpha\in\Delta`$. All roots take values in $`\lbrace1,-1\rbrace`$
at $`t`$. Consequently $`t^2`$ and $`t^{-1}\overline t`$ lie in
the centre of $`G(\mathbb C)`$, where the bar denotes split
real-form conjugation. Conjugation by $`t`$ therefore preserves
$`G(\mathbb R)`$. The Cartan involution acts on $`T`$ by inversion.
Since $`t^2`$ is central, conjugation by $`t`$ commutes with the
Cartan involution and hence preserves $`K`$. It fixes $`M`$ pointwise.
Write $`c_t`$ for conjugation by $`t`$ on $`G(\mathbb R)`$. Then
$`c_t\circ p`$ is a connected double covering homomorphism of
$`G(\mathbb R)`$. By the uniqueness of the connected double cover proved
below, there is a
continuous group automorphism $`\widetilde c_t`$ such that
$`p\circ\widetilde c_t=c_t\circ p`$. The lift fixes $`z`$.

On the two opposite root spaces for any root $`\beta`$, conjugation
by $`t`$ multiplies by the same sign $`\beta(t)=\beta(t)^{-1}`$.
It follows that conjugation carries the normalized rotation for
$`\beta`$ to itself with its parameter multiplied by $`\beta(t)`$.
The same identity holds for the lifted rotations by uniqueness of
path lifting at the identity. For a simple root $`\alpha`$, if
$`\xi(m_\alpha)=-1`$, then $`\widetilde m_\alpha^2=z`$ and
$`\widetilde c_t(\widetilde m_\alpha)=\widetilde m_\alpha^{-1} =z\widetilde m_\alpha`$. If $`\xi(m_\alpha)=1`$, the endpoint is
fixed. Since $`z`$ and the simple lifted endpoints generate
$`\widetilde M`$, for every $`x\in\widetilde M`$ we have

$$
\widetilde c_t(x)=z^{\epsilon(p(x))}x,
\qquad (-1)^{\epsilon(m)}=\xi(m),\quad \epsilon(m)\in\lbrace0,1\rbrace.
$$

Thus $`\delta_1\circ\widetilde c_t`$ has central character $`\chi_2`$.
The uniqueness of the genuine irreducible representation with this
central character gives
$`\delta_1\circ\widetilde c_t\simeq\delta_2`$.

On $`\widetilde K`$, the lift multiplies each normalized compact
root generator by a sign. Pullback therefore preserves the spectral
bound defining a pseudospherical compact type. Let $`\mu_1`$ and $`\mu_2`$
be genuine irreducible pseudospherical representations of $`\widetilde K`$.
Their restrictions to $`\widetilde M`$ are genuine irreducible
pseudospherical representations by
[[node:unitary_shimura.pseudospherical_extension|Proposition 5.2]].
Apply the Cartan assertion to these restrictions. Their equivalence
after pullback implies $`\mu_1\circ\widetilde c_t\simeq\mu_2`$ by
the same proposition. $`\square`$

**Covering comparison.** For a split, algebraically simply connected
almost-simple group, any two connected double covering homomorphisms
of $`G(\mathbb R)`$ are isomorphic over $`G(\mathbb R)`$.

**Proof.** Let $`\epsilon_1`$ and $`\epsilon_2`$ be the monodromy characters
of the two covers on $`\pi_1(G(\mathbb R),1)`$, with values in
$`\lbrace1,-1\rbrace`$. For each root $`\alpha`$, consider the based loop obtained
by traversing its normalized real rotation from $`0`$ to $`2\pi`$.
The rootwise metaplectic criterion for a connected double cover
determines the value of either monodromy character on this loop from
the root system. The two values therefore coincide.

If $`\epsilon_1\epsilon_2`$ were nontrivial, the quotient of the universal
covering group by its kernel in $`\pi_1(G(\mathbb R),1)`$ would be a
connected double covering group. Its monodromy would be trivial on
every normalized full rotation, so every root would be nonmetaplectic.
The same criterion gives a metaplectic root, by choosing a root of
maximal length. This contradiction gives $`\epsilon_1=\epsilon_2`$.
The two covers are consequently the quotient of the same universal
covering group by the same subgroup. $`\square`$

**Lean verification.** The action of complex normalizer elements on the
real points, the lifting criterion for a covering homomorphism, the
finite Cartan character comparison, and preservation of the compact
spectral bound under reversal of the rotations are formalized in
`PseudosphericalNormalizerTransport.lean`. In
`ComplexTorusCharacterValues.lean`, the declaration
`exists_complexTorusPoint_with_simpleRoot_signs` realizes the prescribed
signs on the actual complex points of the split torus and proves that
every root character takes a value of square one there. It uses the
comparison of the differentials of the given algebraic characters
with the roots of the real split Cartan. The declaration
`complexTorus_conj_real_root_exponential` in
`AlgebraicRootCurveTransport.lean` proves the signed action on each
original real root exponential. The declaration
`exists_complexNormalizer_with_simpleRoot_signs` in
`ComplexTorusRootNormalizer.lean` combines these assertions for a
connected real group with the given split Cartan and spanning root
directions. The resulting complex point normalizes the real group, and
its conjugation squares to the identity there. The declaration
`complexTorus_conjugation_commutes_cartanInvolution` shows that this
conjugation commutes with the original Cartan involution and fixes the
real points of the split Cartan. In
`DoubleCoverDifference.lean`, the quotient of the fibre product by the
diagonal kernel is a double cover, and a based loop lifts to a loop in
the quotient precisely when the two original lifts both close or both
fail to close. Agreement of the nontrivial monodromy on a common family
of loops in every connected double cover implies unique lifting of base
automorphisms. In `CoverRotationMonodromy.lean`, the lift of a full
rank-one rotation ends at the square of the lifted half rotation. The
declaration `IsNormalizedRootFamily.exists_for_second_cover` in
`NormalizedRootFamilyCoverComparison.lean` realizes the same normalized
rank-one Lie homomorphisms and projected rotations in a second cover.
The declaration `existsUnique_cover_lift_of_algebraic_cartan` derives
unique lifting for the original connected cover from the given compatible
split Cartan and its algebraic root comparisons. The declarations
`existsUnique_original_cover_lift_of_complex_normalizer` and
`exists_original_pseudospherical_normalizer_transitivity` verify the
unique lift and both transitivity assertions under the original
hypotheses. Each depends only on `propext`, `Classical.choice`, and
`Quot.sound`.

This is distinct from ordinary Weyl invariance, which fixes each
pseudospherical class and cannot establish this transitivity.
