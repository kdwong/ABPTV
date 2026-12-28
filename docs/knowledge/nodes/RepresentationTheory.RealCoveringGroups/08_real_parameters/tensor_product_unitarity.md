---
id: unitary_shimura.tensor_product_unitarity
title: Unitarizability of External Tensor Products
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.HarishChandra
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.invariant_hermitian_forms
  - unitary_shimura.split_central_character_unitarity
  - unitary_shimura.tensor_product_irreducibility
  - unitary_shimura.normalized_principal_series
lean:
  modules:
    - LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.TensorProductUnitarity
    - LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.PiTensorProductUnitarity
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviSelectedProductUnitarity
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLinearLeviSphericalRestriction
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductBorelLogarithms
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviEquation82b
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLinearLeviProductUnitarity
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviFullFactorUnitarity
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviProductCriteria
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalAlgebraicLeviEquation82b
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalAlgebraicLinearLeviEquation83b
  declarations:
    - Langlands.RealCoveringGroups.exists_piTensorProductInnerProductCore
    - Langlands.RealCoveringGroups.isUnitarizable_externalPiTensorProduct_iff
    - Langlands.RealCoveringGroups.isUnitarizableDistinguishedConstituent_iff_of_levi_covering_product
    - Langlands.RealCoveringGroups.linearLevi_sphericalRestriction_and_complementarySeries_eq
    - Langlands.RealCoveringGroups.factorComplementarySeries_eq_spherical_of_connected_inducing_maps
    - Langlands.RealCoveringGroups.factorProductSubgroupMap_mulSingle_coe_of_coordinate
    - Langlands.RealCoveringGroups.originalLinearLeviBorel_logarithmic_surjective_and_trace
    - Langlands.RealCoveringGroups.isUnitarizableDistinguishedConstituent_iff_linearLevi_of_fixed_product
    - Langlands.RealCoveringGroups.originalLevi_unitarizable_iff_splitCenter_and_full_factors
    - Langlands.RealCoveringGroups.originalLevi_linear_and_covering_criteria
    - Langlands.RealCoveringGroups.originalAlgebraicLevi_covering_unitarity
    - Langlands.RealCoveringGroups.originalAlgebraicLevi_linear_unitarity
    - Langlands.RealCoveringGroups.originalLeviFactor_logarithm_coordinates_of_cartan_map
    - Langlands.RealCoveringGroups.OriginalLeviEquation82b
source:
  spans:
    - artifact: abptv-unitary-shimura-2007
      locator: Equations (8.2)(b) and (8.3)(b), pp. 725–726
---

# Unitarizability of External Tensor Products

Let $`I`$ be finite. For each $`i\in I`$, let $`V_i`$ be a nonzero complex vector space with a group action $`\rho_i`$ of $`K_i`$ and an infinitesimal action $`\sigma_i`$ of a real Lie algebra $`\mathfrak g_i`$ by complex-linear endomorphisms. The external tensor product has space $`V=\bigotimes_{i\in I}V_i`$ and group action $`\bigotimes_i\rho_i(k_i)`$. Let $`\mathfrak g`$ act by the sum of the operators $`\sigma_i(p_iX)`$ in their respective factors, where the real linear map $`(p_i)_i:\mathfrak g\to\bigoplus_i\mathfrak g_i`$ is surjective. A positive definite Hermitian form is invariant if the group preserves it and every real infinitesimal action is skew-adjoint. [[node:unitary_shimura.invariant_hermitian_forms|Invariant Hermitian forms]].

**Proposition.** The external tensor product admits an invariant positive definite Hermitian form if and only if each factor does. This includes the binary product with $`\mathfrak g=\mathfrak g_1\oplus\mathfrak g_2`$ and the coordinate projections.

**Proof.** Given such forms $`h_i`$, the tensor form is determined by

$$
h\left(\bigotimes_i v_i,\bigotimes_i w_i\right)=\prod_i h_i(v_i,w_i).
$$

Every tensor belongs to a product of finite-dimensional subspaces. Orthonormal bases there show positivity. The empty tensor carries the scalar form on $`\mathbb C`$. Group invariance follows on pure tensors, and the infinitesimal identity is the sum of the skew-adjointness identities in the individual coordinates. Sesquilinearity gives both identities on $`V`$.

Conversely, fix an index $`i`$ and a nonzero vector $`w_j\in V_j`$ for each $`j\ne i`$. Tensoring with these vectors embeds $`V_i`$ in $`V`$, since linear functionals taking each $`w_j`$ to one give a left inverse. Pull an invariant positive definite form back along this embedding. The compact group supported at $`i`$ preserves the resulting form. For every $`Y\in\mathfrak g_i`$, surjectivity provides $`X\in\mathfrak g`$ with $`p_iX=Y`$ and $`p_jX=0`$ for $`j\ne i`$. Skew-adjointness for $`X`$ therefore gives skew-adjointness for $`Y`$. $`\square`$

For the Lie algebra of the Levi covering product, the projection
differentials give the required surjectivity. Evaluating the
complexified product action on $`1\otimes X`$ gives the sum of
the real factor actions in these projected directions. Thus the
criterion applies to the tensor action furnished by the simple
subquotient comparison.

**Proposition (finite-index restriction).** Let $`Q`$ be an irreducible module for a group $`K`$ and
$`\mathfrak l_{\mathbb C}`$, with the covariance relation between the two actions. Let $`H\le K`$ have
finite index. Suppose $`p:K'\to H`$ and $`r:\mathfrak l'\to\mathfrak l`$ are surjective and a nonzero
module $`W`$ embeds in the pullback of $`Q`$ by an intertwiner for both actions. Then $`Q`$ is
unitarizable if and only if $`W`$ is. If $`W`$ is an external tensor product with the product actions of
the preceding proposition, this is equivalent to unitarizability of every factor.

**Proof.** Surjectivity makes the image an $`(\mathfrak l,H)`$-submodule and identifies its invariant
forms with the invariant forms of $`W`$. The finite-index unitarizability criterion for a nonzero
invariant subspace of an irreducible covariant module applies to this image. Apply the tensor
criterion for the last assertion. $`\square`$

**Corollary.** The proposition applies to the distinguished simple subquotient of a principal series
whenever the prescribed compact type determines that subquotient uniquely and $`W`$ has the indicated
embedding. In particular, if $`W`$ is the tensor of a split central line with parameter $`\nu_Z`$ and a
derived constituent $`J`$, the condition is $`\mathrm{Re}\nu_Z=0`$ and unitarizability of $`J`$.

**Proof.** Uniqueness identifies the chosen simple quotient with the distinguished constituent.
Apply the proposition and the [[node:unitary_shimura.split_central_character_unitarity|split central character criterion]].
$`\square`$

**Proposition.** Let $`V`$ be the original joint module of a principal series,
and let $`S/N`$ be its distinguished simple subquotient. Assume compact
covariance. Suppose that the pullback of $`V`$ to a covering product is
identified with its full smooth induced module, with a surjection onto a
finite-index compact subgroup and the compatible real and complex Lie
algebra identifications. Write $`G'`$ for the covering product and
$`B'`$ and $`K'`$ for its inducing and compact subgroups. Assume
$`G'=B'K'`$. Let $`P`$ be the smooth module
induced from a split subrepresentation of the pulled-back coefficient.
Let $`b`$ be an injective intertwiner from the selected compact type into
the original compact type after pullback. Suppose each type has the
specified distinguished simple subquotient and the original compact
occurrence lifts to $`S`$ and survives injectively in $`S/N`$. Normalize
the original lift and the selected compact occurrence in $`P`$ so that
their composites with $`b`$ and the coefficient inclusion, respectively,
both evaluate to $`bv`$ at the identity for each selected vector $`v`$.
Then the original distinguished constituent is unitarizable if and
only if the distinguished constituent of $`P`$ is unitarizable.

**Proof.** Transport the induced inclusion and retraction of $`P`$
through the full pullback equivalence. In the full induced module,
the two maps of the selected compact type given by the original
lift and the inclusion through $`P`$ have the same value at the
identity. Compact equivariance gives equality on the compact group.
The inducing transformation law then gives equality on the entire
product. Thus the original compact lift lies in the selected summand
and survives in the quotient. The finite-index embedding of the
selected simple constituent into the original quotient gives the
claimed equivalence. $`\square`$

**Corollary (the Levi covering product).** Suppose multiplication gives a surjective local
diffeomorphism from a finite product of the connected factors to an open subgroup of the Levi.
Assume the Borel and compact inverse-image identities, finite index of the compact image, and the
compact multiplicity-one and smooth factorization hypotheses of the preceding proposition. Choose a
split irreducible tensor summand of the pulled-back finite Cartan coefficient. Suppose the selected
factor coefficients have smooth compact extensions of level at most $`1/2`$ with the prescribed Cartan
restrictions and factor criteria. If the normalized inducing inclusion and compact inclusion agree
on the selected coefficient space, the original distinguished constituent is unitarizable precisely
when each corresponding distinguished factor constituent is unitarizable.

**Proof.** Compact semisimplicity lifts the original compact type through the numerator of the
distinguished quotient. Its multiplicity one permits normalization at the identity. In the product,
compact Frobenius reciprocity and Schur's lemma give multiplicity one from the irreducible common
Cartan restriction. The identity Cartan intertwiner supplies the product orbit with the same
evaluation. The preceding proposition applies to this summand. The
[[node:unitary_shimura.tensor_product_irreducibility|tensor subquotient comparison]] identifies its
distinguished constituent with the tensor of the selected constituents. Apply the tensor criterion.
$`\square`$

For the original Levi, the Cartan, logarithm and half-sum identities verify the coefficient
comparison. The connected kernels of the factor retractions map trivially to the finite ambient
Cartan. On each factor Borel the two vector logarithms have the same Cartan differential. Their
differentials kill the positive root spaces, since a Lie character kills brackets. Their difference
therefore factors through the finite group of components and vanishes. Additivity gives the product
logarithm. The derivative of the restricted covering identifies the adjoint traces, giving the
half-sum identity on each factor. The logarithms vanish on the compact Cartans because those groups
are finite.

The compact comparison uses the same coefficient inclusion. Matching root rotations have the same
projection and the same initial point, so uniqueness of lifts identifies them. Conjugation by the
quarter-turns extends the comparison from simple roots to every root up to reversal. Evaluating at
$`\pi`$ gives the corresponding half-turn or its inverse. Thus the same choice of matched roots gives
both the rotation and endpoint comparisons. In each coordinate the selected coefficient embeds in
the original restriction, so it inherits the spectral exclusion and the action of the distinguished
involution. When the half-turns are involutive generators, the spectral exclusion makes that Cartan
action trivial. With the prescribed compact extensions, the rotation criterion extends the Cartan
tensor inclusion. In common coefficient coordinates its underlying linear map is the normalized
inducing inclusion. Smoothness of the compact restrictions follows by taking the finitely many basis
orbit maps of the factor coefficients.

**Corollary (linear Levi character).** Let $`L`$ be a linear Levi with
smooth normalized Borel and compact factors and finite compact Cartan of
exponent two. Suppose the Borel meets every component of $`L`$ and the
Cartan retraction has connected kernel. For an ambient scalar compact
character trivial on the compact intersection with the ambient identity
component, the distinguished series on $`L`$ with that restricted character
has the same complementary series as the spherical family on $`L`$ with
the same retraction, logarithm, and positive roots.

**Proof.** The kernel of the retraction lies in $`L^\circ`$, so each
component represented in the Borel is also represented in the finite
Cartan. The restricted character is trivial on the compact intersection
with $`L^\circ`$, because inclusion carries $`L^\circ`$ into the ambient
identity component. The distinguished restriction for each character
is the same normalized spherical family on $`L^\circ`$. The restricted
retractions agree because they have the same original values.
$`\square`$

**Corollary (spherical Levi product).** Let $`L`$ and the members $`L_i`$
of a finite family of factors have smooth Iwasawa factorizations
$`L=B_0K_0`$ and $`L_i=B_iK_i`$. Let $`p\colon\prod_i L_i\to S`$ be a
surjective covering homomorphism onto an open subgroup $`S\leq L`$
with $`B_0S=L`$.
Suppose that the inverse images of $`B_0`$ and $`K_0`$ under the composite
with the inclusion of $`S`$ are $`\prod_i B_i`$ and $`\prod_i K_i`$,
respectively. Assume the finite Cartan retractions and the smooth
Borel logarithms of the normalized principal series on $`L`$ and
its factors. Suppose that the logarithms vanish on the compact
Cartans, that the product logarithm is the sum of the factor
logarithms in the ambient coordinates, and that the ambient
positive-root half-sum restricts to the factor half-sums. At every
ambient parameter, the spherical distinguished constituent on $`L`$
is unitarizable if and only if the spherical distinguished
constituent on every $`L_i`$ is unitarizable at the restricted parameter.

**Proof.** Trivial Cartan coefficients give the scalar line on each factor and on the product. Its
tensor identification intertwines the normalized inducing actions by the logarithm and half-sum
identities. Vanishing of the logarithms on the compact Cartans identifies both compact restrictions
with the trivial representation. The Cartan retractions give the distinguished compact orbits with
identity evaluation and multiplicity one. The preceding covering-product comparison applies with the
identity as coefficient inclusion and retraction. $`\square`$

For the original linear factor maps, the logarithmic identity on each Cartan follows from the chain
rule in the specified coordinates. The positive root spaces and the finite component quotient give
the identity on each factor Borel as above. The Borel covering transports the adjoint traces, hence
the half-sums. Additivity on the product now verifies the hypotheses of the corollary. For a scalar
compact character trivial on the compact subgroup of the identity component, the component
restriction of [Lemma 4.20](https://doi.org/10.1090/S0894-0347-06-00530-3), under its hypotheses, identifies the same unitarity condition with that
of the connected spherical factor. The prescribed connected Cartan retraction is determined by its
composite with the inclusion of the finite Cartan.

The separate specialization to this case is recorded in the reference edition. [exists_compactExtension_of_factorProductCartan_coordinate](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/LeviProductCompactRotations.lean#L180).

The separate comparison is recorded in the reference edition. [isUnitarizable_realAction_externalPiTensorProduct_iff](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/LeviPiTensorProductUnitarity.lean#L25).

The reference edition records the separate assertions. [isUnitarizableDistinguishedConstituent_iff_of_finiteIndex_embedding](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/LeviDistinguishedProductUnitarity.lean#L44).

For the selected constituent, the projection and inclusion of the finite-index summand preserve both actions. The fixed-product proof therefore compares the invariant forms directly on that summand.
