---
id: unitary_shimura.split_central_character_unitarity
title: Unitarity of the Split Central Character
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.normalized_induction_stages
lean:
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitCentralCharacterUnitarity
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitCentralPrincipalSeries
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviSplitCentralFactor
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviSplitSeriesTransport
  declarations:
    - Langlands.RealCoveringGroups.norm_splitExponentialCharacter_eq_one_iff
    - Langlands.RealCoveringGroups.re_parameterPullback_eq_zero_iff
    - Langlands.RealCoveringGroups.isUnitarizable_splitCentralLine_iff
    - Langlands.RealCoveringGroups.exists_splitCentralPrincipalSeries_eval_equiv
    - Langlands.RealCoveringGroups.exists_splitCentralPrincipalSeries_eval_equiv_of_surjective
    - Langlands.RealCoveringGroups.splitCentralPrincipalSeries_distinguished_and_unitarity_iff
    - Langlands.RealCoveringGroups.splitCentralPrincipalSeries_distinguished_and_unitarity_iff_of_surjective
    - Langlands.RealCoveringGroups.exists_levi_splitCentralFactor
    - Langlands.RealCoveringGroups.exists_levi_splitCentral_covering_coordinate
    - Langlands.RealCoveringGroups.exists_levi_splitCentralExponential_of_positiveCartan
    - Langlands.RealCoveringGroups.comap_cartanFixedSubgroup_eq_bot_of_antifixed_exponential
    - Langlands.RealCoveringGroups.splitCentralVectorGroup_distinguished_and_unitarity_iff
    - Langlands.RealCoveringGroups.splitCentralVectorGroup_normalizedPrincipalSeries_distinguished_and_unitarity_iff
    - Langlands.RealCoveringGroups.splitCentralVectorGroup_normalizedInducingData
    - Langlands.RealCoveringGroups.splitCentralPrincipalSeries_selectedCompact_and_unitarity_iff
    - Langlands.RealCoveringGroups.splitCentralPrincipalSeries_selectedCompact_and_unitarity_iff_of_borel_logarithm
source:
  spans:
    - artifact: abptv-unitary-shimura-2007
      locator: Equations (8.2)(b), (8.3)(b), and (8.4)(a), pp. 725–726
---

# Unitarity of the Split Central Character

Let \(Z\) be a group equipped with a surjective homomorphism
\(\log_Z\) to the additive group of a real vector space \(\mathfrak z\).
For a real-linear map \(\nu_Z\colon\mathfrak z\to\mathbb C\), the
[[node:unitary_shimura.normalized_induction_stages|exponential character]]
is \(z\mapsto\exp(\nu_Z(\log_Z z))\). The parameter \(\nu_Z\) is called
purely imaginary if \(\operatorname{Re}\nu_Z(X)=0\) for all
\(X\in\mathfrak z\).

**Proposition.** The exponential character has absolute value one
at every \(z\in Z\) if and only if \(\nu_Z\) is purely imaginary.
If \(D_Z\colon\mathfrak z'\to\mathfrak z\) is a surjective real-linear
map, then \(\nu_Z\circ D_Z\) is purely imaginary if and only if \(\nu_Z\) is.
For the complex line with trivial compact action and infinitesimal action
\(X\cdot v=\nu_Z(X)v\), unitarizability is equivalent to the same condition.

**Proof.** For each \(z\in Z\),
\[
\bigl|\exp(\nu_Z(\log_Z z))\bigr|
=\exp\bigl(\operatorname{Re}\nu_Z(\log_Z z)\bigr).
\]
Since the real exponential takes the value \(1\) only at \(0\), the
first assertion follows from surjectivity of \(\log_Z\). The second
assertion follows from surjectivity of \(D_Z\). For a Hermitian form
\(h\) on the line, the infinitesimal invariance equation is
\[
h(\nu_Z(X)v,w)+h(v,\nu_Z(X)w)
=2\operatorname{Re}\nu_Z(X)\,h(v,w)=0.
\]
If \(h\) is positive definite, setting \(v=w=1\) gives
\(\operatorname{Re}\nu_Z(X)=0\). Conversely, when the real part vanishes,
the standard Hermitian form on the complex line satisfies both
invariance equations. \(\square\)

For the normalized principal series of the connected split centre,
the compact action and the Cartan coefficient are both trivial, and
the positive-root sum is empty. Every induced function satisfies
$f(z)=\exp(\nu_Z(\log_Z z))f(1)$. Conversely, for every complex scalar
$v$, the function $z\mapsto\exp(\nu_Z(\log_Z z))v$ is smooth, has the
required covariance, and is fixed by the compact group. Thus
evaluation at the identity identifies the entire smooth compact-finite
induced representation with the scalar line. Differentiating at the
identity sends its real Lie action to multiplication by
$\nu_Z(d\log_Z(X))$.

The line is the distinguished simple constituent, since the compact
type is trivial and has multiplicity one. If $d\log_Z$ is surjective,
the criterion for the scalar infinitesimal action gives unitarizability
of this constituent exactly when $\nu_Z$ is purely imaginary.

For the vector group of a real subspace, the inducing subgroup is
the whole group, the compact subgroup is trivial, and the logarithm
is the identity. The finite Cartan is their intersection. The
retraction onto it is unique, so the preceding criterion applies to
the normalized principal series used in the Levi product.

Let the Levi inclusion be a smooth injective homomorphism. Suppose
its differential sends the lifted central coordinates to the
corresponding ambient Cartan coordinates. By naturality of the
exponential, the image of the Levi exponential on these coordinates
equals the restriction of the ambient positive Cartan exponential.
Injectivity of the Levi inclusion gives the product identity for the
Levi exponential. Injectivity of the ambient positive Cartan
exponential gives injectivity of this homomorphism.

Let $\mathfrak z$ be the centre subspace of the split Cartan
coordinates. Suppose the differential of the Levi Borel inclusion
is injective, its image contains the central tangent vectors, and the
Levi Borel logarithm differential gives the prescribed coordinates
on those vectors. For $X\in\mathfrak z$ let $Y$ denote its unique lift
to the Levi Borel Lie algebra. By naturality of the exponential,
$\exp(Y)$ represents the prescribed positive split central
exponential of $X$. The logarithm at $\exp(Y)$ is its differential
applied to $Y$, namely $X$ in the full Cartan coordinates. The
central exponential and its differential are therefore injective.
The Cartan involution acts by inversion on the positive split
exponential, so its fixed subgroup intersects this factor trivially.
The adjoint traces of the central vector group vanish.

For the resulting central factor, take the inducing subgroup to be
the full vector group, the compact subgroup to be trivial, and the
logarithm to be the identity in the central coordinates. The same
evaluation proof applies to the inclusion of the full inducing
subgroup. With these subgroup maps and the empty positive-root set,
the constituent is unitarizable exactly when
$\operatorname{Re}(\nu|_{\mathfrak z})=0$.

The same conclusion holds for the irreducible Cartan coefficient
selected on the Levi product. Since the central compact subgroup
is trivial, its Cartan coefficient is equivalent to the scalar
trivial type. The trivial action on the selected space is a
smooth compact extension of level zero. The coefficient
equivalence intertwines the normalized induced actions, and
the compact type equivalence preserves the nonzero occurrences
in their simple subquotients. Thus the purely imaginary condition
holds for the distinguished constituent on the selected space
with the same central logarithm.
