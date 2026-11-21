---
id: unitary_shimura.tensor_product_unitarity
title: Unitarizability of External Tensor Products
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.invariant_hermitian_forms
  - unitary_shimura.split_central_character_unitarity
  - unitary_shimura.tensor_product_irreducibility
  - unitary_shimura.normalized_principal_series
lean:
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.TensorProductUnitarity
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.PiTensorProductUnitarity
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviPiTensorProductUnitarity
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviTensorUnitarity
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviDistinguishedProductUnitarity
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviSelectedInducingUnitarity
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviSelectedProductUnitarity
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviSphericalProductUnitarity
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviSphericalProductTraces
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLinearLeviProductUnitarity
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLinearLeviFullFactorUnitarity
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLinearLeviSphericalRestriction
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviCartanSummandLifts
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviNormalizedProductUnitarity
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductBorelLogarithms
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviBorelNormalization
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductCompactRotations
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductCartanSelection
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviCompactExtensionUnitarity
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductSelectedUnitarity
  declarations:
    - Langlands.RealCoveringGroups.tensorProductLieAction
    - Langlands.RealCoveringGroups.isUnitarizable_externalTensorProduct_iff
    - Langlands.RealCoveringGroups.exists_piTensorProductInnerProductCore
    - Langlands.RealCoveringGroups.isUnitarizable_externalPiTensorProduct_iff
    - Langlands.RealCoveringGroups.isUnitarizable_realAction_externalPiTensorProduct_iff
    - Langlands.RealCoveringGroups.isUnitarizable_iff_of_finiteIndex_pullback_embedding
    - Langlands.RealCoveringGroups.isUnitarizable_iff_factors_of_finiteIndex_pullback_embedding
    - Langlands.RealCoveringGroups.isUnitarizable_iff_splitCenter_of_finiteIndex_pullback_embedding
    - Langlands.RealCoveringGroups.isUnitarizableDistinguishedConstituent_iff_of_finiteIndex_embedding
    - Langlands.RealCoveringGroups.isUnitarizableDistinguishedConstituent_iff_splitCenter_of_productComparison
    - Langlands.RealCoveringGroups.isUnitarizableDistinguishedConstituent_iff_of_selected_inducing_summand
    - Langlands.RealCoveringGroups.isUnitarizableDistinguishedConstituent_iff_of_compatible_compact_orbits
    - Langlands.RealCoveringGroups.isUnitarizableDistinguishedConstituent_iff_of_selected_product_factors
    - Langlands.RealCoveringGroups.isUnitarizableDistinguishedConstituent_iff_of_levi_covering_product
    - Langlands.RealCoveringGroups.isUnitarizableDistinguishedConstituent_iff_spherical_levi_covering_product
    - Langlands.RealCoveringGroups.isUnitarizableDistinguishedConstituent_iff_spherical_levi_product_of_logarithmic_traces
    - Langlands.RealCoveringGroups.isUnitarizableDistinguishedConstituent_iff_linearLevi_of_fixed_product
    - Langlands.RealCoveringGroups.isUnitarizableDistinguishedConstituent_iff_linearLevi_splitCenter_and_full_factors
    - Langlands.RealCoveringGroups.isUnitarizableDistinguishedConstituent_iff_linearLevi_connected_factors
    - Langlands.RealCoveringGroups.linearLevi_sphericalRestriction_and_complementarySeries_eq
    - Langlands.RealCoveringGroups.factorComplementarySeries_eq_spherical_of_connected_inducing_maps
    - Langlands.RealCoveringGroups.exists_compatible_normalizedPiProduct_lifts_of_cartan_summand
    - Langlands.RealCoveringGroups.isUnitarizableDistinguishedConstituent_iff_of_normalized_levi_product
    - Langlands.RealCoveringGroups.factorProductSubgroupMap_mulSingle_coe
    - Langlands.RealCoveringGroups.factorProductSubgroupMap_mulSingle_coe_of_coordinate
    - Langlands.RealCoveringGroups.leviBorel_logarithm_normalization_of_covering
    - Langlands.RealCoveringGroups.originalLeviBorel_normalization_on_comap
    - Langlands.RealCoveringGroups.originalLeviBorel_factor_logarithm_of_cartan_coordinates
    - Langlands.RealCoveringGroups.originalLinearLeviBorel_factor_logarithm_and_parameter
    - Langlands.RealCoveringGroups.exists_splitCenter_factorBorel_maps_of_comap
    - Langlands.RealCoveringGroups.originalLinearLevi_product_factor_logarithms_and_parameters
    - Langlands.RealCoveringGroups.leviProduct_logarithms_of_borel_cartan_coordinates
    - Langlands.RealCoveringGroups.originalLevi_fullBorel_logarithm_of_connected_pullback
    - Langlands.RealCoveringGroups.exists_factorProduct_compactRotation_eq_or_reverse
    - Langlands.RealCoveringGroups.exists_compactExtension_of_factorProductCartan_coordinate
    - Langlands.RealCoveringGroups.doubleCoverPullback_projected_rotation_conjugation_of_product
    - Langlands.RealCoveringGroups.exists_factorProduct_rotationIndices_and_halfTurns
    - Langlands.RealCoveringGroups.exists_selectedCartanTensor_of_levi_product
    - Langlands.RealCoveringGroups.originalLevi_cartanCoordinate_eq_second_projection
    - Langlands.RealCoveringGroups.originalLevi_compactCoordinate_eq_second_projection
    - Langlands.RealCoveringGroups.exists_fullLeviCartan_coefficient_of_rotationMatch
    - Langlands.RealCoveringGroups.exists_fullLevi_pseudospherical_factorTypes_of_rotationMatch
    - Langlands.RealCoveringGroups.isUnitarizableDistinguishedConstituent_iff_of_levi_compact_extensions
    - Langlands.RealCoveringGroups.leviProduct_unitarizable_iff_of_factor_comparisons
    - Langlands.RealCoveringGroups.leviProduct_unitarizable_iff_splitCenter_and_full_factors
source:
  spans:
    - artifact: abptv-unitary-shimura-2007
      locator: Equations (8.2)(b) and (8.3)(b), pp. 725–726
---

# Unitarizability of External Tensor Products

Let \(V_1,V_2\) be nonzero complex vector spaces. For \(i=1,2\), let
\(\rho_i\) be a representation of a group \(K_i\) on \(V_i\), and let
\(\sigma_i\) be a representation of a real Lie algebra \(\mathfrak g_i\)
by complex-linear endomorphisms of \(V_i\). The **external tensor product**
has space \(V_1\otimes_{\mathbb C}V_2\), with the \(K_1\times K_2\)-action
\((k_1,k_2)\mapsto \rho_1(k_1)\otimes\rho_2(k_2)\) and the
\(\mathfrak g_1\oplus\mathfrak g_2\)-action
\[
(X_1,X_2)\mapsto \sigma_1(X_1)\otimes 1+1\otimes\sigma_2(X_2).
\]
Here unitarizability means existence of a positive definite Hermitian
form invariant under the group action and skew-invariant under the real
Lie-algebra action, as defined in
[[node:unitary_shimura.invariant_hermitian_forms|invariant Hermitian forms]].

**Proposition.** The external tensor product is unitarizable if and only
if both factors are unitarizable.

**Proof.** Given invariant positive definite forms \(h_i\) on \(V_i\),
the tensor product inner product on \(V_1\otimes_{\mathbb C}V_2\) is given by
\[
h(v_1\otimes v_2,w_1\otimes w_2)=h_1(v_1,w_1)h_2(v_2,w_2).
\]
The two invariance identities for \(h\) follow on pure tensors by the
identities for \(h_i\). They extend to all tensors by sesquilinearity.
Conversely, let \(h\) be an invariant positive definite form on the tensor
product. Fix \(0\ne w\in V_2\). The map \(v\mapsto v\otimes w\) is injective,
since a linear functional on \(V_2\) taking the value \(1\) at \(w\) gives
a left inverse. The map intertwines the actions of \(K_1\) and
\(\mathfrak g_1\) on \(V_1\) with their restrictions from the product.
Hence the pullback of \(h\) is an invariant positive definite form on
\(V_1\). Interchanging the factors gives such a form on \(V_2\). \(\square\)

**Proposition.** Let $V_i$ be nonzero complex vector spaces indexed
by a finite set $I$. Let $K_i$ act on $V_i$, and let the real Lie
algebra $\mathfrak g_i$ act on $V_i$ by complex-linear endomorphisms.
Suppose the real Lie action of $\mathfrak g$ on $\bigotimes_i V_i$
is the sum of the factor actions in their own coordinates through
linear maps $p_i\colon\mathfrak g\to\mathfrak g_i$, and assume
the tuple of the $p_i$ is surjective. With the external action of
$\prod_i K_i$, the tensor is unitarizable exactly when every
factor is unitarizable.

**Proof.** For a family of positive definite factor forms $h_i$,
separating a factor and using the binary tensor form gives a
positive definite form $h$ by induction on $|I|$. The empty tensor
is equipped with the scalar form on $\mathbb C$. The formula is
$$
h\left(\bigotimes_i v_i,\bigotimes_i w_i\right)
  = \prod_i h_i(v_i,w_i).
$$
Compact invariance follows on pure tensors from compact invariance
of each $h_i$. For a real infinitesimal direction $X$, the sum of
the two infinitesimal terms at each coordinate is the factor
skew-invariance identity in the direction $p_i(X)$ multiplied by
the product of the other factor form values. Both identities
extend by sesquilinearity.

Conversely, fix a factor and fix a nonzero vector in each other
factor. Tensoring with these vectors is injective because a pure
tensor of nonzero vectors over the field is nonzero. The
restriction of the positive form along this map is invariant
under the compact elements supported in the chosen factor.
Joint surjectivity of the $p_i$ gives every infinitesimal
direction supported there, proving invariance of the restricted
form under the factor Lie algebra. $\square$

For the Lie algebra of the Levi covering product, the projection
differentials give the required surjectivity. Evaluating the
complexified product action on $1\otimes X$ gives the sum of
the real factor actions in these projected directions. Thus the
criterion applies to the tensor action furnished by the simple
subquotient comparison.

**Proposition.** Let $V$ be an irreducible joint module for a group $K$
and the complexification of a real Lie algebra $\mathfrak l$, with
compatible actions. Let $H$ be a subgroup of finite index in $K$.
Suppose that there are surjective homomorphisms
$p:K_1\times K_2\to H$ and
$r:\mathfrak l_1\oplus\mathfrak l_2\to\mathfrak l$.
If the external tensor product $V_1\otimes V_2$ admits an injective
intertwiner into the pullback of $V$ along $p$ and $r$ for both actions,
then $V$ is unitarizable if and only if both factors are unitarizable.

**Proof.** The image of the intertwiner is nonzero and invariant under
$H$ and $\mathfrak l$ by surjectivity. Equip it with the restricted
actions. The finite-index unitarizability theorem for a nonzero
invariant subspace identifies its unitarizability with that of $V$.
Invariance under either action on the image is equivalent to
invariance under its pullback, again by surjectivity. The intertwiner
is an isomorphism onto the image, so the preceding proposition
applies. $\square$

If the first factor is the split central line, with trivial compact
action and real Lie algebra action by the scalar parameter, its
unitarizability is equivalent to vanishing of the real part of the
central parameter. This is the split central character criterion.

Suppose the product of the split central line and the derived
constituent is a simple subquotient of a principal series isomorphic
to a surjective pullback of the restricted principal series.
Assume that the prescribed compact type is pulled back from the
restricted compact group, occurs in the restriction of the original
constituent, and specifies a unique simple subquotient of the
restricted principal series. The descent and finite-index embedding
propositions supply the embedding required above. On $1\otimes X$,
the complex joint intertwining identity is the real infinitesimal
identity. Consequently the original distinguished constituent is
unitarizable exactly when the central parameter is purely imaginary
and the derived constituent is unitarizable.


**Corollary.** Suppose the type $\mu$ specifies a distinguished
simple subquotient of a joint module, and choose such a
subquotient $Q$ with compact group $K$ and real Lie algebra
$\mathfrak l$. Assume covariance under $K$. Let $H\subseteq K$
have finite index, and let the compact group and real Lie algebra
of a nonzero representation $W$ map surjectively to $H$ and
$\mathfrak l$. If $W$ embeds into the pullback of $Q$ as a joint
module, the distinguished constituent is unitarizable if and only
if $W$ is unitarizable.

**Proof.** Uniqueness of the distinguished constituent identifies
its unitarizability with that of $Q$. Apply the finite-index
criterion to the given embedding into the pullback of $Q$.
$\square$

**Proposition.** Let $V$ be the original joint module of a principal series,
and let $S/N$ be its distinguished simple subquotient. Assume compact
covariance. Suppose that the pullback of $V$ to a covering product is
identified with its full smooth induced module, with a surjection onto a
finite-index compact subgroup and the compatible real and complex Lie
algebra identifications. Write $G'$ for the covering product and
$B'$ and $K'$ for its inducing and compact subgroups. Assume
$G'=B'K'$. Let $P$ be the smooth module
induced from a split subrepresentation of the pulled-back coefficient.
Let $b$ be an injective intertwiner from the selected compact type into
the original compact type after pullback. Suppose each type has the
specified distinguished simple subquotient and the original compact
occurrence lifts to $S$ and survives injectively in $S/N$. Normalize
the original lift and the selected compact occurrence in $P$ so that
their composites with $b$ and the coefficient inclusion, respectively,
both evaluate to $bv$ at the identity for each selected vector $v$.
Then the original distinguished constituent is unitarizable if and
only if the distinguished constituent of $P$ is unitarizable.

**Proof.** Transport the induced inclusion and retraction of $P$
through the full pullback equivalence. In the full induced module,
the two maps of the selected compact type given by the original
lift and the inclusion through $P$ have the same value at the
identity. Compact equivariance gives equality on the compact group.
The inducing transformation law then gives equality on the entire
product. Thus the original compact lift lies in the selected summand
and survives in the quotient. The finite-index embedding of the
selected simple constituent into the original quotient gives the
claimed equivalence. $\square$

The required lifts can be chosen from the compact realizations. On the
original side, a nonzero occurrence of the compact type in the
distinguished quotient lifts through the numerator by compact
semisimplicity. Multiplicity one in the original principal series
allows the lift to be rescaled to the prescribed ambient orbit. On
the product side, the inducing representation and the selected
compact representation have the same irreducible Cartan restriction.
Compact Frobenius reciprocity and Schur's lemma give multiplicity one.
The identity Cartan intertwiner gives the orbit in the normalized
product, with identity evaluation. When the compact lift and the
normalized inducing inclusion agree on coefficient vectors, the two
evaluations in the finite-index comparison coincide.

When the selected inducing coefficient and compact type are the
tensors of specified factor coefficients and compact types, take
the simple tensor subquotient of their distinguished factor
constituents. Apply the finite-index comparison just proved,
followed by the tensor unitarity criterion. The original
distinguished constituent is therefore unitarizable precisely when
each specified distinguished factor constituent is.

For a surjective local diffeomorphism from the product of the factors
onto an open subgroup of the Levi, the subgroup preimage identities give
the compact and inducing homomorphisms into the Levi. The principal-series
comparison is the pullback of functions along this homomorphism. Its
evaluation at the identity is the original evaluation, since the
homomorphism preserves the identity. It intertwines the compact and
differentiated actions. The preceding criterion therefore applies when
the selected normalized inducing inclusion and compact lift agree on
coefficient vectors and the compact restriction on the product has the
stated properties.

For factor Cartan subgroups $M_i=B_i\cap K_i$, the compact
restriction is supplied by smooth factorization in the product and
smoothness of the inducing representation. Smoothness of its finitely
many basis orbit maps gives smoothness of the action on the product
with the coefficient space. The compact restriction then uses the
product of the actual inclusions $M_i\hookrightarrow K_i$.

A split inclusion of the chosen Cartan tensor into the ambient
Cartan coefficient extends to the normalized inducing action by
the Cartan, logarithm, and half-sum identities. For the compact
action, compose the same inclusion with the tensor of the factor
Cartan equivalences and apply the rotation endpoint criterion.
In the common coefficient coordinates, this tensor equivalence is
the difference between the inducing and compact coordinate maps.
Consequently the two extensions have the same underlying linear map.

For the original normalized Levi series, take the inducing,
compact, and Cartan homomorphisms to be the restrictions of the
same covering map. The product of the connected factor retraction
kernels maps trivially under the ambient retraction into its
discrete Cartan. On the product Cartan itself the restrictions
commute with the retractions. Thus the Cartan normalization holds
on the full inducing product. Additivity gives the split logarithm
identity on the product, and the Borel adjoint traces give the
half-sum identity on each factor. The common Cartan lifts then apply.
Choose finite complex coordinates on the Cartan tensor to realize the two lift
maps and apply the covering product criterion to the actual
normalized principal series.

On the Levi covering product, restriction to one inducing coordinate
is the original factor lift. By surjectivity of the factor projection,
its base homomorphism carries the entire original factor Borel into
the base Levi Borel. Restrict it to these Borels and compare the
original logarithms in their split Cartan coordinates. Their
differentials agree on the Cartan through the coordinate map induced
by the factor differential. The vanishing on positive generalized
root spaces and finiteness of the component quotient give agreement
on the full Borel. The coordinate projection square transports
this identity to the logarithms on the actual inducing product.

The Borel inside the original Levi is smoothly isomorphic to the Borel–Levi
intersection inside the ambient group. The original split Cartan lies in the
differential image of the intersection, so the prescribed Cartan derivative
of the restricted logarithm proves its surjectivity. The same smooth
isomorphism carries the adjoint trace formula for the retained positive roots
to the Borel inside the Levi.

For a covering projection, the Borel logarithm is composed with
the restricted projection on the Borel inverse image. The chain
rule identifies its differential with the original differential
composed with the covering Lie algebra isomorphism. Surjectivity
and the adjoint trace identity follow. The pulled-back logarithm
vanishes on the lifted compact Cartan because the base compact
Cartan is finite and its logarithm has values in a real vector
group.

The restriction of the product map to one compact coordinate is
also the original factor lift. For each simple root, the factor
rotation and the prescribed Levi rotation have the same projection
and start at the identity. Uniqueness of covering lifts identifies
these paths. The quarter-turn reflection identities extend the
comparison to every root up to reversal. The comparison holds in
the compact subgroup used in the principal-series pullback.
Choose one matching ambient root for each factor root. The
identity at $\pi$ and the inverse formula for the reversed
parameter give the half-turn identity with the same matched root.
Thus the signed rotation identities for the unitarizability
criterion and the half-turn identities for Cartan selection
use the same matching.

For each factor suppose that an irreducible Cartan coefficient
selected by this construction has a smooth compact extension
of level at most $1/2$, and that the resulting normalized
distinguished constituent has the stated factor unitarizability
criterion. The hypotheses for this factor comparison may use
the embedding into the original coordinate restriction, the
half-turn spectral exclusion, the inherited scalar action,
and triviality when the half-turns are involutive generators.
Choose the extensions for the coefficients of the single
selected tensor. Apply the product comparison to its inclusion
and retraction. The full Levi constituent is then unitarizable
exactly when all the factor criteria hold.

Pull back the ambient compact Cartan representation by the Cartan
restriction of the Levi product. Finiteness of the factor Cartans
gives a split irreducible tensor summand. Its individual coefficients
embed in the coordinate restrictions of the same Cartan pullback.
The compact and Cartan restrictions agree on each coordinate. Thus
each matched half-turn has the original spectral exclusion, which
passes to the selected coefficient. The scalar action at a
distinguished involution passes through the same embedding. If
the factor half-turns are involutions and generate its Cartan,
the coordinate pullback is trivial on that Cartan.

When the chosen factor coefficients have smooth compact extensions
on their coefficient spaces, the Cartan retractions supply the
distinguished occurrences in the normalized series. On the ambient
Levi the compact orbit has identity evaluation and multiplicity one.
On each factor the triviality of the logarithm on the compact Cartan
identifies the compact inducing restriction with the specified
coefficient. The finiteness of that Cartan and the smooth logarithm
give smoothness of the normalized inducing action. These are the
occurrences used in the product unitarizability comparison.

**Corollary (linear Levi character).** Let $L$ be a linear Levi with
smooth normalized Borel and compact factors and finite compact Cartan of
exponent two. Suppose the Borel meets every component of $L$ and the
Cartan retraction has connected kernel. For an ambient scalar compact
character trivial on the compact intersection with the ambient identity
component, the distinguished series on $L$ with that restricted character
has the same complementary series as the spherical family on $L$ with
the same retraction, logarithm, and positive roots.

**Proof.** The kernel of the retraction lies in $L^\circ$, so each
component represented in the Borel is also represented in the finite
Cartan. The restricted character is trivial on the compact intersection
with $L^\circ$, because inclusion carries $L^\circ$ into the ambient
identity component. The distinguished restriction for each character
is the same normalized spherical family on $L^\circ$. The restricted
retractions agree because they have the same original values.
$\square$

**Corollary (spherical Levi product).** Let $L$ and the members $L_i$
of a finite family of factors have smooth Iwasawa factorizations
$L=B_0K_0$ and $L_i=B_iK_i$. Let $p\colon\prod_i L_i\to S$ be a
surjective covering homomorphism onto an open subgroup $S\leq L$
with $B_0S=L$.
Suppose that the inverse images of $B_0$ and $K_0$ under the composite
with the inclusion of $S$ are $\prod_i B_i$ and $\prod_i K_i$,
respectively. Assume the finite Cartan retractions and the smooth
Borel logarithms of the normalized principal series on $L$ and
its factors. Suppose that the logarithms vanish on the compact
Cartans, that the product logarithm is the sum of the factor
logarithms in the ambient coordinates, and that the ambient
positive-root half-sum restricts to the factor half-sums. At every
ambient parameter, the spherical distinguished constituent on $L$
is unitarizable if and only if the spherical distinguished
constituent on every $L_i$ is unitarizable at the restricted parameter.

**Proof.** Realize the product inducing coefficient on the scalar
line by pulling back the ambient normalized inducing coefficient
to $\prod_i B_i$. The scalar tensor equivalence identifies this
coefficient with the tensor of the factor inducing coefficients.
On the same scalar line use the trivial compact coefficient of
$\prod_i K_i$. The inducing and compact restrictions to the product
Cartan are trivial, since the logarithms vanish there. The compact
Cartan retractions give the distinguished occurrences, the ambient
compact orbit with identity evaluation, and its multiplicity one.
The product inducing coefficient is smooth in the charts pulled
back along the Borel restriction of the covering.
Apply the Levi covering product criterion with the identity
inclusion and retraction of the inducing coefficient and the
identity inclusion of the compact coefficient. $\square$

It suffices to verify the logarithmic equality on the inclusion of
each factor. Since the logarithm is a homomorphism to a vector group,
these equalities give its sum formula on the product. If the
logarithmic differentials of the factors are surjective and the
positive-root sums give the Borel adjoint traces, the differential of
the Borel covering identifies these traces with the trace on the
product Lie algebra. Restriction to each coordinate gives the
positive-root sum equality required in the corollary.

For the original linear Levi with the restriction of the ambient
pseudospherical character, apply the equality with the spherical
complementary series for the same inducing data. The covering
multiplication is furnished by the connected central and simple
factor homomorphisms. Its restriction to the Borel agrees on each
coordinate with the original factor homomorphism. The coordinate
map of a factor is its Cartan differential conjugated by the
specified coordinate isomorphisms. If the logarithmic differentials
give those coordinates on the two Cartans, the chain rule gives the
comparison on the factor Cartan. The Lie algebra of the factor
Borel is the sum of its Cartan and the positive root spaces,
and the Borel has finitely many components. Uniqueness of the
vector character therefore gives the comparison on the whole
factor Borel. The conclusion compares the original distinguished Levi
constituent with the specified spherical constituents on the connected
factors at the parameters obtained from these Cartan maps.

On an original factor, suppose the scalar compact character is
trivial on the compact subgroup of the identity component. Under
the hypotheses of the component restriction of Lemma 4.20, the
original distinguished constituent and the spherical constituent
on the identity component have the same unitarizability condition
at each parameter. The equality uses the prescribed Cartan retraction
of the connected factor, since its composite with the inclusion into
the original finite Cartan uniquely determines it.
