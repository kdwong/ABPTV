---
id: unitary_shimura.split_central_character_unitarity
title: Unitarity of the Split Central Character
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.HarishChandra
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.normalized_induction_stages
lean:
  modules:
    - LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.SplitCentralCharacterUnitarity
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitCentralPrincipalSeries
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviSplitCentralFactor
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviSplitSeriesTransport
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviProductGeometry
  declarations:
    - Langlands.RealCoveringGroups.re_parameterPullback_eq_zero_iff
    - Langlands.RealCoveringGroups.isUnitarizable_splitCentralLine_iff
    - Langlands.RealCoveringGroups.exists_splitCentralPrincipalSeries_eval_equiv_of_surjective
    - Langlands.RealCoveringGroups.splitCentralPrincipalSeries_distinguished_and_unitarity_iff_of_surjective
    - Langlands.RealCoveringGroups.exists_levi_splitCentral_covering_coordinate
    - Langlands.RealCoveringGroups.exists_levi_splitCentralExponential_of_positiveCartan
    - Langlands.RealCoveringGroups.comap_cartanFixedSubgroup_eq_bot_of_antifixed_exponential
    - Langlands.RealCoveringGroups.splitCentralVectorGroup_normalizedPrincipalSeries_distinguished_and_unitarity_iff
    - Langlands.RealCoveringGroups.splitCentralVectorGroup_inducingData
    - Langlands.RealCoveringGroups.splitCentralPrincipalSeries_selectedCompact_and_unitarity_iff
    - Langlands.RealCoveringGroups.splitCentralPrincipalSeries_selectedCompact_and_unitarity_iff_of_borel_logarithm
    - Langlands.RealCoveringGroups.exists_originalLevi_splitCentralCoordinate
source:
  spans:
    - artifact: abptv-unitary-shimura-2007
      locator: Equations (8.2)(b), (8.3)(b), and (8.4)(a), pp. 725–726
---

# Unitarity of the Split Central Character

Let $`Z`$ be a group equipped with a surjective homomorphism
$`\log_Z`$ to the additive group of a real vector space $`\mathfrak z`$.
For a real-linear map $`\nu_Z\colon\mathfrak z\to\mathbb C`$, the
[[node:unitary_shimura.normalized_induction_stages|exponential character]]
is $`z\mapsto\exp(\nu_Z(\log_Z z))`$. The parameter $`\nu_Z`$ is called
purely imaginary if $`\mathrm{Re}\nu_Z(X)=0`$ for all
$`X\in\mathfrak z`$.

**Proposition.** The exponential character has absolute value one
at every $`z\in Z`$ if and only if $`\nu_Z`$ is purely imaginary.
If $`D_Z\colon\mathfrak z'\to\mathfrak z`$ is a surjective real-linear
map, then $`\nu_Z\circ D_Z`$ is purely imaginary if and only if $`\nu_Z`$ is.
For the complex line with trivial compact action and infinitesimal action
$`X\cdot v=\nu_Z(X)v`$, unitarizability is equivalent to the same condition.

**Proof.** For each $`z\in Z`$,

$$
\bigl|\exp(\nu_Z(\log_Z z))\bigr|
=\exp\bigl(\mathrm{Re}\nu_Z(\log_Z z)\bigr).
$$

Since the real exponential takes the value $`1`$ only at $`0`$, the
first assertion follows from surjectivity of $`\log_Z`$. The second
assertion follows from surjectivity of $`D_Z`$. For a Hermitian form
$`h`$ on the line, the infinitesimal invariance equation is

$$
h(\nu_Z(X)v,w)+h(v,\nu_Z(X)w)
=2\mathrm{Re}\nu_Z(X)\thinspace h(v,w)=0.
$$

If $`h`$ is positive definite, setting $`v=w=1`$ gives
$`\mathrm{Re}\nu_Z(X)=0`$. Conversely, when the real part vanishes,
the standard Hermitian form on the complex line satisfies both
invariance equations. $`\square`$

**Proposition (the split central factor).** Let $`Z`$ be the connected central factor with full inducing subgroup, trivial compact subgroup, trivial Cartan coefficient and empty positive-root set. Suppose $`\log_Z`$ is smooth with surjective differential. Evaluation at the identity identifies the normalized induced representation with its distinguished scalar constituent. That constituent is unitarizable if and only if $`\mathrm{Re}\nu_Z=0`$.

**Proof.** Covariance forces $`f(z)=\exp(\nu_Z(\log_Z z))f(1)`$. Every scalar value at the identity extends by this formula to a smooth compact-finite function. Hence evaluation is an isomorphism and the trivial compact type has multiplicity one. The real infinitesimal action is $`\nu_Z\circ d\log_Z`$, so the preceding proposition applies. For a vector group with identity logarithm the hypotheses hold directly. If the Cartan coefficient is the irreducible one selected on the product, its compact subgroup is trivial and its coefficient is equivalent to the trivial scalar type. This equivalence respects the induced actions and the compact occurrences in their simple subquotients. The trivial compact extension has level zero. $`\square`$

**Proposition (identification of the positive central subgroup).** Suppose a smooth injective Levi inclusion identifies the lifted central tangent coordinates with their ambient Cartan coordinates. Suppose also that the differential of the Levi Borel inclusion is injective, contains the central directions in its image, and that the Levi Borel logarithm has the prescribed differential on those directions. Then the lifted central exponential agrees under inclusion with the ambient positive Cartan exponential. It is an injective homomorphism with injective differential, and its intersection with the fixed compact group is trivial.

**Proof.** Naturality identifies the two exponentials, and injectivity of the inclusion transfers the ambient product law. For a central coordinate $`X`$, let $`Y`$ be its unique Levi Borel tangent lift. The Borel logarithm on $`\exp(Y)`$ equals its differential on $`Y`$, hence equals $`X`$. This left inverse proves both injectivity assertions. The involution acts by inversion on the positive Cartan subgroup, and its vector coordinates are torsion-free. Hence the identity is its only fixed point. The central adjoint traces vanish since the central factor is abelian. $`\square`$

The reference edition records the separate assertions. [exists_levi_splitCentralFactor](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/LeviSplitCentralFactor.lean#L81) · [splitCentralVectorGroup_distinguished_and_unitarity_iff](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/LeviSplitCentralFactor.lean#L345).

The split central group is a vector group in additive coordinates. The kernel of its trivial retraction is the full Borel subgroup and is therefore simply connected and locally path connected. The original assertion for the full Borel subgroup and trivial compact subgroup is recorded in the [reference edition](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/LeviSplitCentralFactor.lean#L438).

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/08_real_parameters/split_central_character_unitarity.md) includes supplementary proofs for this entry.
