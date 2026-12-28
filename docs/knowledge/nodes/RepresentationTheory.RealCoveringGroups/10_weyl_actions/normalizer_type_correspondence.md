---
id: unitary_shimura.normalizer_type_correspondence
title: Irreducible representations of the compact normalizer over a fixed type
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.notation
- unitary_shimura.root_endpoint_and_weyl_comparisons
- unitary_shimura.linear_pseudospherical_types
- unitary_shimura.pseudospherical_extension
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Equation (10.1) and Lemma 10.2, pp. 727–728
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactNormalizerTypes
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactNormalizerWeylQuotient
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalNormalizerTypeCorrespondence
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteClassEquivalence
  declarations:
  - Langlands.RealCoveringGroups.NormalizerType
  - Langlands.RealCoveringGroups.compactNormalizerMultiplicityEquivHom
  - Langlands.RealCoveringGroups.compactNormalizerMultiplicityRepresentation_apply
  - Langlands.RealCoveringGroups.compactNormalizerEvaluationEquiv
  - Langlands.RealCoveringGroups.compactNormalizerEvaluationEquiv_tmul
  - Langlands.RealCoveringGroups.compactNormalizerTypeEquiv
  - Langlands.RealCoveringGroups.realCompactNormalizerQuotientEquiv
  - Langlands.RealCoveringGroups.coveredCompactNormalizerQuotientEquiv
  - Langlands.RealCoveringGroups.originalCompactNormalizerQuotient_surjective
  - Langlands.RealCoveringGroups.originalCompactNormalizerWeylEquiv
  - Langlands.RealCoveringGroups.originalNormalizerTypeEquiv
  - Langlands.RealCoveringGroups.exists_quotientEquiv_of_class_relation
  - Langlands.RealCoveringGroups.nonempty_normalizerTensor_equiv_of_cartanEquiv
  - Langlands.RealCoveringGroups.nonempty_representationEquiv_comp_mulEquiv_iff
  - Langlands.RealCoveringGroups.nonempty_dual_representationEquiv
  - Langlands.RealCoveringGroups.dual_comp_mulEquiv
  - Langlands.RealCoveringGroups.isotypic_of_normalizerTensor_equiv
  - Langlands.RealCoveringGroups.nonempty_cartanEquiv_of_normalizerTensor_equiv
  - Langlands.RealCoveringGroups.isotypic_of_normalizerTensor_equiv_comp_denominator
---

# Irreducible representations of the compact normalizer over a fixed type

**Lemma.** With the notation of [[result:10.2]], let $`F`$ be the fixed
irreducible inducing representation of $`\widetilde M`$, and let $`\mu_0`$
be its extension to $`\widetilde K`$. The quotient homomorphism
$`q\colon\widetilde M'\to W`$ of (10.1) identifies
$`\widetilde M'/\widetilde M`$ with the Weyl group of the full real
normalizer of the split Cartan. The assignments

$$
[\sigma]\longmapsto [E_\sigma\otimes F],
\qquad
[\tau]\longmapsto [\mathrm{Hom}_{\widetilde M}(F,E_\tau)]
$$

are inverse bijections between irreducible complex $`W`$-classes and
irreducible complex $`\widetilde M'`$-classes containing $`F`$ on restriction.
In the first assignment, $`n`$ acts on the factors by $`\sigma(q(n))`$
and $`\mu_0(n)`$. In the second, $`q(n)`$ acts by
$`f\mapsto\tau(n)f\mu_0(n^{-1})`$.
The same assertions hold in the linear case.

**Proof.** The normalized compact root rotations represent the simple
reflections and their classes generate the complex normalizer quotient.
Scalar extension from the full real normalizer quotient is injective.
Since its restriction to the compact quotient is surjective, the
inclusion of the compact normalizer induces an isomorphism of the two
real quotients. A surjective covering projection identifies the covered
compact quotient with the linear compact quotient. The denominator is
the inverse image of the finite compact Cartan intersection, hence is
finite for the double cover. For the identity projection it is the
original finite intersection.

The representation-theoretic argument is given in [[result:10.2]].
It uses the fixed compact extension to define the normalizer action
and gives the inverse isomorphisms $`f\otimes w\mapsto f(w)`$ and
$`v\mapsto(w\mapsto v\otimes w)`$. $`\square`$
