---
id: unitary_shimura.spherical_multiplicity_dual_invariants
title: The spherical multiplicity as the dual of the fixed space
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.compact_multiplicity_weyl_action
- unitary_shimura.compact_component_multiplicity
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 10.9, p. 729
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.SphericalMultiplicityDualInvariants
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ProductCompactSphericalMultiplicity
  - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.SphericalMultiplicityPullback
  declarations:
  - Langlands.RealCoveringGroups.normalizerSphericalMultiplicityEquivDualInvariants
  - Langlands.RealCoveringGroups.exists_normalizerSphericalMultiplicity_equiv_of_injective_intertwiner
  - Langlands.RealCoveringGroups.normalizerSphericalMultiplicityEquiv_comp_of_map_eq
  - Langlands.RealCoveringGroups.normalizerSphericalMultiplicityEquiv_precomp
  - Langlands.RealCoveringGroups.normalizerSphericalPrecomp
  - Langlands.RealCoveringGroups.sphericalCompactMultiplicityEquivDualInvariants
  - Langlands.RealCoveringGroups.exists_trivial_intertwiner_of_invariant_functional
  - Langlands.RealCoveringGroups.nontrivial_trivial_intertwiningMap_of_fixed
  - Langlands.RealCoveringGroups.representationContragredientEquiv
  - Langlands.RealCoveringGroups.externalTensorFixedEquiv
  - Langlands.RealCoveringGroups.externalTensorFixedEquiv_tmul
  - Langlands.RealCoveringGroups.externalTensorQuotientFixedEquiv
  - Langlands.RealCoveringGroups.externalTensorSphericalMultiplicityEquiv
  - Langlands.RealCoveringGroups.productCompactNormalizerEquiv
  - Langlands.RealCoveringGroups.productCompactNormalizerEquiv_val
  - Langlands.RealCoveringGroups.productCompactNormalizerQuotientEquiv
  - Langlands.RealCoveringGroups.productCompactNormalizerQuotientEquiv_mk
  - Langlands.RealCoveringGroups.externalTensorCompactSphericalMultiplicityEquiv
verification:
  alignment: pending
---

# The spherical multiplicity as the dual of the fixed space

**Proposition.** Let $`H`$ be a finite normal subgroup of a group $`N`$,
and let $`V`$ be a representation of $`N`$ over a field $`k`$ in which
$`|H|`$ is invertible. Restriction to $`V^H`$ gives an equivalence of
$`N/H`$-representations

$$
\mathrm{Hom}_H(V,k)\space\simeq\space(V^H)^*.
$$

Here $`H`$ acts trivially on $`k`$. The action on the right is the
contragredient of the quotient action on $`V^H`$.

**Proof.** The averaging map $`P(v)=|H|^{-1}\sum_{h\in H}hv`$ takes
values in $`V^H`$ and restricts to the identity there. For an
$`H`$-invariant linear functional $`f`$, one has $`f(Pv)=f(v)`$. Conversely,
a linear functional $`\ell`$ on $`V^H`$ extends to an $`H`$-invariant
functional $`\ell\circ P`$ since $`P(hv)=P(v)`$ for $`h\in H`$. This proves
that restriction is a linear equivalence. For $`n\in N`$, both actions
are given by precomposition with $`n^{-1}`$. Since $`n^{-1}`$ preserves
$`V^H`$, restriction intertwines them. $`\square`$

For the actual compact normalizer $`N=K\cap N_G(A)`$ and
$`H=K\cap A`$, the comparison with the normalizer multiplicity
identifies this equivalence with the spherical case of the action
on $`\mathrm{Hom}_{K\cap A}(V,\mathbb C)`$ in [[node:unitary_shimura.compact_multiplicity_weyl_action|Definition 10.5]].

**Corollary.** Under the same hypotheses on $`H`$ and $`k`$, let $`V`$
and $`W`$ be representations of $`N`$ and let $`i:V\to W`$ be an injective
intertwiner. If $`\mathrm{Hom}_H(V,k)`$ is nonzero and
$`\mathrm{Hom}_H(W,k)`$ is irreducible, precomposition with $`i`$
is an equivalence of the spherical multiplicity representations.

**Proof.** The restriction $`i:V^H\to W^H`$ is injective, so
its dual is surjective. By the proposition this dual map corresponds
to precomposition on the spherical multiplicities. Its kernel is a
proper subrepresentation of the irreducible source, since its target
is nonzero. The kernel is zero. $`\square`$

**Proposition.** Let $`p:N\to N'`$ be a homomorphism, and let
$`H`$ and $`H'`$ be normal subgroups of $`N`$ and $`N'`$, respectively,
with $`p(H)=H'`$.
For a representation $`V`$ of $`N'`$ over $`k`$, restriction along $`p`$
identifies $`\mathrm{Hom}_{H'}(V,k)`$, pulled back along
$`N/H\to N'/H'`$, with the spherical multiplicity of the restricted
representation of $`N`$.

**Proof.** The two spaces consist of the same linear functionals
on $`V`$, since every element of $`H'`$ is the image of an element of
$`H`$. In both spaces the class of $`n\in N`$ acts by precomposition
with the action of $`p(n)^{-1}`$. $`\square`$

**Corollary.** For two representations of the same normalizer,
precomposition with a representation equivalence identifies their
spherical multiplicities as representations of the quotient.

**Proof.** Precomposition preserves invariance under the Cartan
kernel and commutes with the action of the inverse normalizer
element on the argument of a functional. Precomposition with
the inverse equivalence gives its inverse. $`\square`$

**Corollary.** Let $`M`$ be a finite group acting linearly on a complex
vector space $`V`$. If there is a nonzero $`M`$-invariant linear functional
$`f:V\to\mathbb C`$, then $`V`$ contains the trivial representation of $`M`$.

**Proof.** Choose $`v`$ with $`f(v)\ne 0`$. The vector
$`w=|M|^{-1}\sum_{m\in M} m v`$ is fixed by $`M`$ and satisfies $`f(w)=f(v)`$.
Thus $`z\mapsto zw`$ is an injective intertwiner from the trivial
representation. $`\square`$

Conversely, a nonzero fixed vector $`w`$ gives a nonzero invariant
functional. Choose a linear functional $`f`$ with $`f(w)=1`$ and
compose it with the averaging projection. The resulting invariant
functional takes the value $`1`$ at $`w`$.


**Proposition.** Let $`M_1,M_2`$ be finite groups and let $`V_i`$ be
a complex representation of $`M_i`$ for $`i=1,2`$. The tensor of
the inclusions of the fixed spaces induces an isomorphism

$$
V_1^{M_1}\otimes_{\mathbb C} V_2^{M_2}
\space\simeq\space(V_1\otimes_{\mathbb C}V_2)^{M_1\times M_2}.
$$

**Proof.** The image of a pure tensor of fixed vectors is fixed
under the product action. The tensor of the two averaging maps
is a left inverse to the resulting map. A product-fixed vector
is fixed by each factor separately. Thus each average, acting
on its own tensor factor, fixes this vector. Their composite
is the tensor of the two averages, so it is also a right
inverse on the product-fixed space. $`\square`$

**Proposition.** Let $`M_i\triangleleft N_i`$ be finite normal
subgroups and let $`V_i`$ be finite-dimensional complex representations
of $`N_i`$, for $`i=1,2`$. Under the quotient isomorphism

$$
(N_1\times N_2)/(M_1\times M_2)\simeq (N_1/M_1)\times(N_2/M_2),
$$

the joint fixed-space representation is the external tensor product
of the two fixed-space representations. The same formula holds for
the spherical multiplicity representations.

**Proof.** The fixed-space isomorphism intertwines the action of a
pair of normalizer representatives on every pure tensor. Hence it
intertwines the action of the quotient. Take contragredients and use
the dual tensor isomorphism for finite-dimensional vector spaces.
$`\square`$

**Lemma.** Let $`A_i,K_i`$ be subgroups of groups $`G_i`$. Put
$`N_i=K_i\cap N_{G_i}(A_i)`$. The compact normalizer of $`A_1\times A_2`$
in $`K_1\times K_2`$ is $`N_1\times N_2`$. The quotient by the intersection
with $`A_1\times A_2`$ maps to the product of the two quotients by taking
the class of each coordinate.

**Proof.** An element $`(x_1,x_2)`$ normalizes $`A_1\times A_2`$ exactly
when each $`x_i`$ normalizes $`A_i`$. Necessity follows by testing
$`(a_1,1)`$ and $`(1,a_2)`$, and sufficiency follows from componentwise
conjugation. The intersection of the product normalizer with
$`A_1\times A_2`$ is $`(A_1\cap N_1)\times(A_2\cap N_2)`$, which gives
the asserted quotient isomorphism. $`\square`$

**Corollary.** In the notation of the preceding lemma, suppose
$`M_i=A_i\cap N_i`$ is finite for $`i=1,2`$. For finite-dimensional
complex representations $`V_i`$ of $`K_i`$, the spherical multiplicity
of the external tensor representation of $`K_1\times K_2`$ is the
external tensor product of their separate spherical multiplicities
under the canonical quotient isomorphism.

**Proof.** The compact normalizer comparison maps its Cartan subgroup
onto $`M_1\times M_2`$. Hence pullback identifies the spherical
multiplicity with that for the product normalizer action. Apply the
product formula on the normalizer quotients. On representatives,
the two quotient maps send the class of a normalizer element to
the pair of classes of its coordinates. $`\square`$

