---
id: unitary_shimura.normalized_principal_series
title: The Smooth Normalized Principal Series
kind: definition
status: formalized
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.smooth_compact_realization
- unitary_shimura.distinguished_induced_constituent
- unitary_shimura.differentiated_induction
- unitary_shimura.harish_chandra_modules
- unitary_shimura.joint_action_algebra
- unitary_shimura.central_double_cover_definition
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.NormalizedPrincipalSeries
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedDistinguishedHarishChandra
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.PrincipalSeriesHarishChandra
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.NormalizedPrincipalSeriesInducingEquiv
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviPrincipalSeriesPullback
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.GenuinePrincipalSeries
  declarations:
  - Langlands.RealCoveringGroups.normalizedInducingRepresentation
  - Langlands.RealCoveringGroups.contMDiff_normalizedInducingRepresentation
  - Langlands.RealCoveringGroups.normalizedInducingRepresentation_comp
  - Langlands.RealCoveringGroups.normalizedPrincipalSeries
  - Langlands.RealCoveringGroups.finite_intertwiningMap_normalizedPrincipalSeries
  - Langlands.RealCoveringGroups.isAdmissible_normalizedPrincipalSeries
  - Langlands.RealCoveringGroups.normalizedPrincipalSeries_gk
  - Langlands.RealCoveringGroups.isHarishChandraModule_normalizedPrincipalSeries_iff
  - Langlands.RealCoveringGroups.normalizedPrincipalSeries_simpleSubquotient_isHarishChandraModule
  - Langlands.RealCoveringGroups.normalizedPrincipalSeriesLieAction
  - Langlands.RealCoveringGroups.normalizedPrincipalSeries_jointAction_globalCenter
  - Langlands.RealCoveringGroups.exists_equiv_differentiatedInduction_of_inducing_equiv
  - Langlands.RealCoveringGroups.exists_differentiatedInduction_inducing_maps_of_split
  - Langlands.RealCoveringGroups.exists_split_differentiatedInduction_over_equiv
  - Langlands.RealCoveringGroups.factorProductSubgroupEquiv
  - Langlands.RealCoveringGroups.factorProductSubgroupMap
  - Langlands.RealCoveringGroups.isLocalHomeomorph_factorProductSubgroupMap
  - Langlands.RealCoveringGroups.exists_factorProductCartanMap
  - Langlands.RealCoveringGroups.exists_equiv_differentiatedInduction_factorProduct_pullback
  - Langlands.RealCoveringGroups.exists_equiv_normalizedPrincipalSeries_of_inducing_equiv
  - Langlands.RealCoveringGroups.exists_distinguished_normalizedPrincipalSeries
  - Langlands.RealCoveringGroups.isGenuine_normalizedPrincipalSeries_of_logarithm_eq_one
  - Langlands.RealCoveringGroups.isGenuine_normalizedPrincipalSeries
verification:
  definition: accepted
  proof: accepted
  alignment: pending
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Sections 4–5 and Definition 5.5
---

# The Smooth Normalized Principal Series

Let $`G`$ be a real Lie group with a compact Lie subgroup $`K`$ and a Lie
subgroup $`B`$. Suppose that the projection $`m:B\to M`$ onto the finite
Cartan component and the logarithm $`\ell:B\to\mathfrak a`$ of the split
component are group homomorphisms, with $`\mathfrak a`$ written additively.
Fix a finite set $`\Delta^+`$ of positive roots and a finite-dimensional
complex representation $`\delta`$ of $`M`$. Put
$`\rho=\tfrac12\sum_{\alpha\in\Delta^+}\alpha`$.

**Definition.** For a complex-valued real-linear parameter $`\nu`$, the
normalized inducing representation is

$$
\sigma_\nu(b)=e^{(\nu+\rho)(\ell(b))}\delta(m(b)).
$$

The normalized principal series, with its compact action, consists of the
smooth $`K`$-finite functions satisfying $`f(bg)=\sigma_\nu(b)f(g)`$, with
right translation by $`K`$. Its complex Lie algebra action is the
[[node:unitary_shimura.differentiated_induction|complexification of differentiated right translation]].

**Lemma.** Let $`p:\widetilde G\to G`$ be a central double cover and
let $`M\subseteq B`$. Use the inverse images of $`B`$, $`K`$, and
$`M`$ for normalized induction on $`\widetilde G`$. Suppose the
Cartan projection is a retraction onto $`p^{-1}(M)`$, and the split
logarithm is pulled back from $`B`$. If the inducing representation
of $`p^{-1}(M)`$ is genuine, then the compact action on the induced
module is genuine for every parameter.

**Proof.** Write $`z`$ for the nonidentity element of the covering kernel.
The Cartan projection sends $`z`$ to itself, and the split logarithm
vanishes at $`z`$ because $`p(z)=1`$. The normalized inducing action
therefore satisfies $`\sigma_\nu(z)=-\mathrm{id}`$. For each induced
function $`f`$ and every $`g\in\widetilde G`$, centrality and the
inducing transformation law give

$$
(z\cdot f)(g)=f(gz)=f(zg)=\sigma_\nu(z)f(g)=-f(g).
$$

This proves genuineness. The same scalar action restricts to invariant
subspaces and descends to their quotients. $`\square`$

**Lemma.** Suppose $`M`$ is discrete, $`\mathfrak a`$ is finite
dimensional, $`m`$ is continuous, and $`\ell`$ is smooth. For every
inducing vector $`v`$, the map $`b\mapsto\sigma_\nu(b)v`$ is smooth.

**Proof.** The linear functional $`\nu+\rho`$ is continuous and smooth
on the finite-dimensional real vector space $`\mathfrak a`$. Hence
$`b\mapsto\exp((\nu+\rho)(\ell(b)))`$ is smooth. At every $`b\in B`$,
the map $`m`$ is constant on a neighborhood of $`b`$. On that
neighborhood, $`\sigma_\nu(-)v`$ is the product of the smooth scalar
factor and the fixed vector $`\delta(m(b))v`$. $`\square`$

**Lemma.** If $`G=BK`$, the multiplicity space in the normalized
principal series is finite dimensional for every finite-dimensional
representation of $`K`$. In particular, the normalized principal series
is admissible.

**Proof.** Let $`\tau`$ be a finite-dimensional
representation of $`K`$ on $`U`$, and write $`V`$ for the inducing
space. For a $`K`$-intertwiner $`F`$ from $`U`$ to the principal series,
put $`E(F)(u)=F(u)(1)`$. For $`b\in B`$ and $`k\in K`$, left equivariance
and the intertwining identity give

$$
F(u)(bk)=\sigma_\nu(b) E(F)(\tau(k)u).
$$

Since every element of $`G`$ has the form $`bk`$, the map $`F\mapsto E(F)`$
is a linear injection into $`\mathrm{Hom}_{\mathbb C}(U,V)`$.
Thus the multiplicity space of $`\tau`$ is finite dimensional. $`\square`$

**Proposition.** Suppose $`G=BK`$. Fix a
[[node:unitary_shimura.harish_chandra_modules|complexification of the compact pair]]
with algebraic group $`K_{\mathbb C}`$ and embedding $`r:K\to K_{\mathbb C}`$.
Put $`\mathfrak g_{\mathbb C}=\mathbb C\otimes_{\mathbb R}\mathrm{Lie}(G)`$.
The normalized principal series on the compact-finite vectors has a unique
rational $`K_{\mathbb C}`$-action extending compact translation and compatible
with its $`\mathfrak g_{\mathbb C}`$-action. It is a Harish-Chandra module if
and only if the Lie action is finitely generated over $`U(\mathfrak g_{\mathbb C})`$.
Every simple subquotient is a Harish-Chandra module.

**Proof.** On each finite-dimensional invariant subspace the smooth
coefficients of the compact action extend to regular functions. Density
makes the extensions agree on intersections and gives covariance for the
extended action. Differentiation of the induced representation gives the
required identity on $`\mathrm{Lie}(K)`$. Complex linearity gives it on
$`\mathrm{Lie}(K_{\mathbb C})`$. For every irreducible rational type,
restriction gives an irreducible compact type and identifies the two
multiplicity spaces. The preceding lemma gives their finite dimension,
leaving precisely the condition on finite generation. Apply the
[[node:unitary_shimura.joint_action_algebra|simple subquotient corollary]]
to obtain the last assertion. $`\square`$

**Proposition.** On any subgroup on which $`\ell`$ vanishes, the inducing
action is the pullback of $`\delta`$ along $`m`$. Assume that there are
smooth factors in $`G=BK`$ and that the inducing action is smooth. Suppose
that a smooth compact type $`\mu`$ restricts irreducibly to $`B\cap K`$,
where its restriction agrees with the pullback of $`\delta`$ and where
$`\ell`$ vanishes. There is a distinguished simple subquotient for the joint
action of $`K`$ and the differentiated Lie algebra, characterized by the occurrence of
$`\mu`$ with multiplicity one.

**Proof.** The exponential factor is one wherever $`\ell`$ vanishes.
The restriction to $`B\cap K`$ is therefore the required compact type.
Apply the [[node:unitary_shimura.distinguished_induced_constituent|distinguished subquotient theorem]]
to the smooth compact realization. $`\square`$

The component homomorphisms and smooth Iwasawa factorization are supplied.

**Proposition.** Assume $`M\leq B\cap K`$, $`Z(G)\leq M`$, $`m|_M=\mathrm{id}_M`$,
and $`\ell|_M=0`$. If $`Z(G)`$ acts on $`\delta`$ by a character $`\chi`$, then
it acts by $`\chi`$ on the normalized principal series and on every subquotient
for the simultaneous compact and Lie algebra actions.

**Proof.** For $`z\in Z(G)`$, the inducing action at $`z`$ is the action of
$`\delta(z)`$ by the hypotheses on $`m`$ and $`\ell`$. For an induced function
$`f`$, the compact action at $`z`$ is $`f(gz)=f(zg)=\chi(z)f(g)`$.
The endomorphism given by $`z`$ is therefore the scalar $`\chi(z)`$
in the algebra generated by the compact and Lie actions. The equality of
endomorphisms persists on every module over that algebra. $`\square`$

**Proposition.** An isomorphism $`e:\delta\to\delta'`$ of inducing types
induces an isomorphism of the normalized principal series at each common
parameter, preserving the compact action and the differentiated Lie
algebra action.

**Proof.** The map on inducing functions is $`f\mapsto e\circ f`$.
The exponential factor in the two inducing actions is the same, so
this map preserves the covariance identity. It preserves smoothness
because $`e`$ is linear between finite-dimensional spaces. It commutes
with right translations and therefore takes compact-finite vectors to
compact-finite vectors. Differentiating $`e\circ f`$ commutes with $`e`$
by the chain rule. Postcomposition with $`e^{-1}`$ is the inverse. $`\square`$

**Corollary.** An equivariant inclusion of finite-dimensional inducing
representations with an equivariant retraction gives a split
inclusion on smooth compact-finite coinduction, preserving the compact
and differentiated Lie algebra actions.

**Proof.** Postcomposition by the two linear maps preserves
equivariance, smoothness, and compact finiteness. It commutes with
differentiated right translation by the chain rule. The composite
fixes every equivariant function by the original retraction identity.
$`\square`$

**Proposition.** Let $`S`$ be an open subgroup of $`G`$ with $`G=BS`$, and let
$`p:G'\to S`$ be a surjective homomorphism and a local diffeomorphism.
Give $`G'`$ the inducing and compact actions of the inverse images of
$`B\cap S`$ and $`K\cap S`$, respectively, or of groups mapping surjectively
onto those inverse images. Give the inducing group the pulled-back
coefficient. The restriction of the original induced module to $`K\cap S`$
and its subsequent pullback are isomorphic to the smooth compact-finite
induced module on $`G'`$. The isomorphism is $`f\mapsto f\circ p`$, with $`S`$
viewed inside $`G`$, and intertwines the complexified differentials.

**Proof.** Equivariance and $`G=BS`$ identify functions on $`S`$ with
functions on $`G`$, with the original inducing action restricted to $`B\cap S`$.
The compact subgroup $`K\cap S`$ has finite index in $`K`$, so the two
compact finiteness conditions agree. Pullback along $`p`$ identifies the
equivariant functions because the inverse image of $`B\cap S`$ contains
the kernel of $`p`$, on which the pulled-back coefficient is trivial.
Local smooth sections yield smooth descent. Surjectivity on the compact
and inducing domains preserves the equivariance and finiteness conditions.
The chain rule gives the stated Lie algebra comparison. $`\square`$

For a product of groups $`G_i`$, if an inverse-image subgroup equals
$`\prod_i D_i`$ inside $`\prod_i G_i`$, the product of the inclusions
$`D_i\hookrightarrow G_i`$ identifies $`\prod_i D_i`$ with that subgroup.
This supplies the surjective comparison on the prescribed inducing
and compact groups when the two inverse-image formulas hold.
The resulting homomorphism from $`\prod_i D_i`$ into the corresponding
ambient subgroup is the product of the factor homomorphisms. Indeed,
the homomorphisms agree on each coordinate subgroup, and these
subgroups generate $`\prod_i D_i`$ for a finite family. In particular,
the inducing coefficient pulled back along the product uses the same
homomorphism as the comparison by multiplication of inducing factors.
For the intersections $`M_i=B_i\cap K_i`$, the same product
homomorphism takes $`\prod_i M_i`$ to the ambient Cartan intersection.
Its composites with the two ambient inclusions agree with the
restrictions of the inducing and compact maps, respectively.
When the product is a covering of the open subgroup, the product
of the factor subgroups is homeomorphic to the inverse image of
the intersection. Restricting the covering to that inverse image
and including the open intersection into the ambient subgroup gives
a local homeomorphism. Thus both subgroup products carry the
Lie structures obtained by pulling back the ambient subgroup charts.

If $`e`$ is the resulting equivalence and $`i`$ and $`r`$ are the induced
inclusion and retraction of a split coefficient summand on $`G'`$, then
$`e^{-1}i`$ and $`re`$ are split on the restricted original module.
Via $`e`$, their values are the pointwise inclusion and retraction of
the original coefficient maps.
