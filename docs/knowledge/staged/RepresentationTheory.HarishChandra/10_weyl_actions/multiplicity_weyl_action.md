---
id: unitary_shimura.multiplicity_weyl_action
title: The Weyl Action on Compact Multiplicity Spaces
kind: definition
status: staged
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.pseudospherical_weyl_invariance
- unitary_shimura.notation
- unitary_shimura.pseudospherical_types
- unitary_shimura.distinguished_factor
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 10.2, equation (10.4), Definition 10.5, equation (10.6), and Definition
      10.7, pp. 727-729
generality:
  reviewed: true
  prompt: "Does the construction avoid assuming that the multiplicity representation is irreducible?"
  verdict: "The Weyl action is defined on every compact multiplicity space, and the set Sigma_W records all its irreducible constituents."
tags:
- unitary-shimura
- abptv
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.ActualNormalizerMultiplicity
    - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.CompactNormalizerCorrespondence
    - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.IsotypicContainment
    - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.IsotypicEvaluation
    - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.NormalizerCorrespondence
    - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.NormalizerIsotypic
    - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.NormalizerMultiplicity
    - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.NormalizerMultiplicityMap
    - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.NormalizerTensorIrreducibility
    - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.NormalizerTensorUnit
    - LanglandsLean.RepresentationTheory.HarishChandra.Modules.QuotientRepresentationIrreducibility
  declarations:
    - Langlands.RealCoveringGroups.normalizerCartanIntersectionEquiv
    - Langlands.RealCoveringGroups.finite_normalizerCartanDenominator
    - Langlands.RealCoveringGroups.compactCartanNormalizerInclusion
    - Langlands.RealCoveringGroups.compactNormalizerTypeRestriction
    - Langlands.RealCoveringGroups.exists_injective_intertwiner_of_isotypic
    - Langlands.RealCoveringGroups.multiplicityEvaluation
    - Langlands.RealCoveringGroups.finrank_multiplicity_tensor_of_isotypic
    - Langlands.RealCoveringGroups.isotypic_of_multiplicityEvaluation_surjective
    - Langlands.RealCoveringGroups.multiplicityTensorUnit
    - Langlands.RealCoveringGroups.multiplicityTensorUnit_injective
    - Langlands.RealCoveringGroups.multiplicityEvaluation_tensor_surjective
    - Langlands.RealCoveringGroups.multiplicityTensorUnit_bijective
    - Langlands.RealCoveringGroups.normalizerTensorTypeEmbedding
    - Langlands.RealCoveringGroups.normalizerTensorTypeEmbedding_injective
    - Langlands.RealCoveringGroups.normalizerTensor_contains
    - Langlands.RealCoveringGroups.normalizerMultiplicity_irreducible_of_contains
    - Langlands.RealCoveringGroups.normalizerTensorEquiv
    - Langlands.RealCoveringGroups.normalizerTensor_equiv_iff
    - Langlands.RealCoveringGroups.normalizerMultiplicityEvaluation_hom_tensor
    - Langlands.RealCoveringGroups.normalizerRestriction_isIsotypic_of_contains
    - Langlands.RealCoveringGroups.normalizerMultiplicityEvaluation_bijective
    - Langlands.RealCoveringGroups.normalizerMultiplicityEvaluationEquiv
    - Langlands.RealCoveringGroups.normalizerMultiplicityEvaluationEquiv_of_finite
    - Langlands.RealCoveringGroups.NormalizerMultiplicity
    - Langlands.RealCoveringGroups.normalizerMultiplicityEquivHom
    - Langlands.RealCoveringGroups.normalizerMultiplicityRepresentation
    - Langlands.RealCoveringGroups.normalizerMultiplicityRepresentation_apply
    - Langlands.RealCoveringGroups.normalizerTensorRepresentation
    - Langlands.RealCoveringGroups.normalizerMultiplicityEvaluation
    - Langlands.RealCoveringGroups.normalizerMultiplicityEvaluationIntertwiner
    - Langlands.RealCoveringGroups.normalizerMultiplicityEvaluation_surjective
    - Langlands.RealCoveringGroups.normalizerMultiplicityEvaluation_surjective_of_contains
    - Langlands.RealCoveringGroups.normalizerMultiplicityMapLinear
    - Langlands.RealCoveringGroups.normalizerMultiplicityMap
    - Langlands.RealCoveringGroups.normalizerMultiplicityMap_injective
    - Langlands.RealCoveringGroups.normalizerMultiplicityEquiv
    - Langlands.RealCoveringGroups.subrepresentationTensorInclusion
    - Langlands.RealCoveringGroups.irreducible_left_of_tensor
    - Langlands.RealCoveringGroups.normalizerTensorRepresentation_irreducible
    - Langlands.RealCoveringGroups.quotient_irreducible_of_normalizerTensor
    - Langlands.RealCoveringGroups.normalizerTensorRepresentation_irreducible_iff
    - Langlands.RealCoveringGroups.normalizerTensorRepresentation_restrict
    - Langlands.RealCoveringGroups.normalizerTensorUnit
    - Langlands.RealCoveringGroups.normalizerTensorUnitIntertwiner
    - Langlands.RealCoveringGroups.normalizerTensorUnit_bijective
    - Langlands.RealCoveringGroups.normalizerTensorUnitEquiv
    - Langlands.RealCoveringGroups.subrepresentationCompSurjectiveOrderIso
    - Langlands.RealCoveringGroups.irreducible_comp_surjective_iff
---

# The Weyl Action on Compact Multiplicity Spaces

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), [Lemma 10.2](https://doi.org/10.1090/S0894-0347-06-00530-3), equation (10.4), [Definition 10.5](https://doi.org/10.1090/S0894-0347-06-00530-3), equation (10.6), and [Definition 10.7](https://doi.org/10.1090/S0894-0347-06-00530-3), pp. 727-729. This entry collects the Weyl action on the stated compact multiplicity spaces and the associated sets of Weyl representations. The paper's hypotheses and its use of the extending compact type are retained.

Use the [[node:unitary_shimura.notation|fixed group notation]]. Fix an irreducible [[node:unitary_shimura.pseudospherical_types|pseudospherical representation]]
$`(\widetilde\delta,F_{\widetilde\delta})`$ of $`\widetilde M`$, and its extension
$`\mu_0`$ to $`\widetilde K`$. Put
$`\widetilde M'=N_{\widetilde K}(\mathfrak a)`$. There is an exact sequence

$$
1\longrightarrow\widetilde M\longrightarrow\widetilde M'
\longrightarrow W\longrightarrow1.
$$

The [[lean:Langlands.RealCoveringGroups.finite_normalizerCartanDenominator|finiteness of the kernel]]
follows from the finiteness of the intersection of the Cartan subgroup with
$`\widetilde K`$ under the identification of this intersection with $`\widetilde M`$.

**Definition.** For a finite-dimensional complex representation
$`(\mu,V_\mu)`$ of $`\widetilde K`$, its $`\widetilde\delta`$-multiplicity space is

$$
V_\mu[\widetilde\delta]
=\mathrm{Hom}_{\widetilde M}(V_\mu,F_{\widetilde\delta}).
$$

This convention is contravariant in $`V_\mu`$. For $`n\in\widetilde M'`$, define

$$
\sigma_\mu(n)(\phi)=
\mu_0(n)\circ\phi\circ\mu(n^{-1}).
$$

**Proposition.** The displayed formula preserves
$`V_\mu[\widetilde\delta]`$, defines a representation of $`\widetilde M'`$,
and is trivial on $`\widetilde M`$. It therefore defines a representation
$`\sigma_\mu`$ of $`W`$.

**Proof.** Let $`m\in\widetilde M`$. Since $`\widetilde M`$ is normal in
$`\widetilde M'`$ and $`\phi`$ is $`\widetilde M`$-equivariant,

$$
\begin{aligned}
\mu_0(n)\phi\mu(n^{-1})\mu(m)
&=\mu_0(n)\phi\mu(n^{-1}mn)\mu(n^{-1})\\
&=\mu_0(n)\mu_0(n^{-1}mn)\phi\mu(n^{-1})\\
&=\mu_0(m)\mu_0(n)\phi\mu(n^{-1}).
\end{aligned}
$$

Thus the result remains an intertwining map. Composition gives
$`\sigma_\mu(n_1)\sigma_\mu(n_2)=\sigma_\mu(n_1n_2)`$, and the identity acts as the identity. For $`m\in\widetilde M`$, the intertwining condition gives
$`\mu_0(m)\phi\mu(m^{-1})=\phi`$. The representation consequently factors through
$`\widetilde M'/\widetilde M=W`$. $`\square`$

**Proposition.** For every $`\nu\in\mathfrak a_\mathbb C^*`$, Frobenius reciprocity identifies

$$
V_\mu[\widetilde\delta]\simeq
\mathrm{Hom}_{\widetilde K}
\bigl(V_\mu,I_{\widetilde G}(\widetilde\delta,\nu)\bigr).
$$

The $`\mu`$-isotypic component of the principal series is therefore

$$
V_\mu[\widetilde\delta]\otimes V_\mu.
$$

**Proof.** Restrict normalized induction to the compact subgroup and apply compact Frobenius reciprocity. The decomposition into compact isotypic components gives the second assertion. $`\square`$

**Definition.** Let
$`\Sigma_{\widetilde K}(\widetilde G,\widetilde\delta)`$ be the set of isomorphism classes of irreducible petite representations $`\mu`$ of $`\widetilde K`$ such that
$`V_\mu[\widetilde\delta]\neq0`$. Let

$$
\Sigma_W(\widetilde G,\widetilde\delta)
=\lbrace[\sigma]:
\sigma\text{ is an irreducible constituent of }
V_\mu[\widetilde\delta]
\text{ for some }\mu\in\Sigma_{\widetilde K}(\widetilde G,\widetilde\delta)\rbrace.
$$

For a linear group the same definitions are used with its pseudospherical character of $`M`$.

**Remark.** The representation $`\sigma_\mu`$ need not be irreducible. In particular, one must compare all its irreducible constituents rather than assign a single Weyl class to each compact type without further hypotheses.

**Remark.** [ABPTV, Lemma 10.2](https://doi.org/10.1090/S0894-0347-06-00530-3) first uses the covariant space
$`\mathrm{Hom}_{\widetilde M}(F_{\widetilde\delta},V_\mu)`$.
Its evaluation isomorphism on the $`\widetilde\delta`$-isotypic subspace is

$$
\mathrm{Hom}_{\widetilde M}(F_{\widetilde\delta},V_\mu)
\otimes F_{\widetilde\delta}
\simeq V_\mu^{(\widetilde\delta)}.
$$

Here $`V_\mu^{(\widetilde\delta)}`$ is the sum of the irreducible
$`\widetilde M`$-subrepresentations isomorphic to $`\widetilde\delta`$.
This covariant multiplicity space is dual to the convention used above.
Comparing the two conventions therefore requires duality. Finite Weyl-group
irreducible representations are self-dual, so the sets of irreducible classes
agree; the two Hom spaces are not equal by definition.
