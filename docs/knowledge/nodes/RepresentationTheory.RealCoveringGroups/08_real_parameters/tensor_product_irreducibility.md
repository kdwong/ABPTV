---
id: unitary_shimura.tensor_product_irreducibility
title: Irreducibility of External Tensor Products
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.HarishChandra
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.joint_action_algebra
  - unitary_shimura.pseudospherical_restriction_classes
  - unitary_shimura.compact_type_level
  - unitary_shimura.parabolic_compact_differential
  - unitary_shimura.periodic_compact_spectrum
  - unitary_shimura.compact_coinduction_exactness
  - unitary_shimura.distinguished_type_subquotient
  - unitary_shimura.linear_pseudospherical_criteria
  - unitary_shimura.imaginary_parameter_group_centralizer
lean:
  modules:
    - LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.TensorProductIrreducibility
    - LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.PiTensorProductIrreducibility
    - LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.TensorProductDistinguishedSubquotient
    - LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.NormalizedInducingPiProduct
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteLeviBorelNormalization
    - LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.ExternalPiTensorDecomposition
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviCartanConjugateConstituents
    - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.IsotypicEvaluation
    - LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.ExternalTensorGroupDecomposition
    - LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.ExternalTensorGroupIrreducibility
    - LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.ExternalTensorCommonEigenvector
    - LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.SmoothExternalTensorGroupDecomposition
    - LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.ExteriorTensorIntertwining
    - LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.ExternalTensorTrivialFactor
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteCartanPiFactorOccurrence
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalBorelLogarithmComparison
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductBorelLogarithms
    - LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.CoinducedPiProductLieAction
    - LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.PiTensorProductJointAction
    - LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.PiTensorProductJointSubquotient
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviChosenProductConstituent
    - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.DistinguishedFiniteIndexEmbedding
    - LanglandsLean.RepresentationTheory.HarishChandra.Modules.JointSubquotientDescent
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductCompactOccurrence
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductCompactSpectrum
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviEquation82b
  declarations:
    - Langlands.RealCoveringGroups.exists_equiv_factorCartan_constituents_of_lifted_conj
    - Langlands.RealCoveringGroups.exists_injective_compact_lift_of_multiplicity_one
    - Langlands.RealCoveringGroups.exists_distinguishedJointNumerator_lift_of_occurrence
    - Langlands.RealCoveringGroups.exists_compactExtension_of_cartanEmbedding
    - Langlands.RealCoveringGroups.hasEigenvalue_externalTensorProduct_left_rotation
    - Langlands.RealCoveringGroups.exists_commonEigenvector_tensor_id_iff
    - Langlands.RealCoveringGroups.irreducible_externalTensorProduct
    - Langlands.RealCoveringGroups.isSmoothFiniteRepresentation_externalPiTensorProduct
    - Langlands.RealCoveringGroups.closure_piCompactRotations_eq_top
    - Langlands.RealCoveringGroups.IsSimpleJointTypeSubquotient.of_common_compact_occurrence
    - Langlands.RealCoveringGroups.endomorphism_isScalar_of_multiplicity_one
    - Langlands.RealCoveringGroups.eq_bot_or_eq_top_of_tensor_invariant
    - Langlands.RealCoveringGroups.piTensorFactorAlgHom
    - Langlands.RealCoveringGroups.eq_bot_or_eq_top_of_piTensorProduct_invariant
    - Langlands.RealCoveringGroups.IsSimpleJointTypeSubquotient
    - Langlands.RealCoveringGroups.isotypicComponent_eq_top_of_multiplicityEvaluation_surjective
    - Langlands.RealCoveringGroups.isSemisimpleModule_of_multiplicityEvaluation_surjective
    - Langlands.RealCoveringGroups.exists_externalTensorProduct_equiv_of_finiteDimensional_irreducible
    - Langlands.RealCoveringGroups.exists_irreducible_externalTensorProduct_factors
    - Langlands.RealCoveringGroups.exists_smooth_irreducible_externalTensorProduct_factors
    - Langlands.RealCoveringGroups.tensorIntertwiningMapComp
    - Langlands.RealCoveringGroups.tensorIntertwiningMapComp_injective
    - Langlands.RealCoveringGroups.exists_tensorEquiv_comp_of_trivial_left
    - Langlands.RealCoveringGroups.exists_externalPiTensorProduct_equiv_of_irreducible
    - Langlands.RealCoveringGroups.exists_cartanFactorEmbedding_of_piTensor_summand
    - Langlands.RealCoveringGroups.exists_split_externalPiTensorProduct_of_nonzero_cartan_pullback
    - Langlands.RealCoveringGroups.originalBorel_vectorCharacter_pullback_eq_of_cartan
    - Langlands.RealCoveringGroups.surjective_mfderiv_of_cartan_coordinates
    - Langlands.RealCoveringGroups.vectorCharacter_noncommPiCoprod_toAdd
    - Langlands.RealCoveringGroups.compactCartanRetraction_comp_eq_of_connected_ker
    - Langlands.RealCoveringGroups.externalPiTensorProduct
    - Langlands.RealCoveringGroups.positiveRootSum_restrict_of_product_covering_logarithmic_traces
    - Langlands.RealCoveringGroups.exists_normalizedInducingRepresentation_piProduct_split_of_cartan_maps
    - Langlands.RealCoveringGroups.splitFactorProductGroupEquiv
    - Langlands.RealCoveringGroups.externalPiTensorProduct_splitFactorEquiv
    - Langlands.RealCoveringGroups.piTensor_map_eq_zero_of_evaluations
    - Langlands.RealCoveringGroups.externalPiTensorProductMap
    - Langlands.RealCoveringGroups.pointwisePiCoinducedMap
    - Langlands.RealCoveringGroups.pointwisePiCoinducedMap_tprod
    - Langlands.RealCoveringGroups.exists_continuousPiTensorProduct_tprod
    - Langlands.RealCoveringGroups.exists_differentiatedCoinduced_piProduct_embedding
    - Langlands.RealCoveringGroups.piTensorProductDifferential
    - Langlands.RealCoveringGroups.piTensorProductDifferential_tprod
    - Langlands.RealCoveringGroups.isSimpleModule_externalPiTensorProduct
    - Langlands.RealCoveringGroups.piTensorProductDifferential_intertwines
    - Langlands.RealCoveringGroups.exists_jointAction_simpleSubquotient_of_externalPiTensorProduct_embedding
    - Langlands.RealCoveringGroups.exists_distinguishedPiProduct_constituent_with_unitarity_iff
    - Langlands.RealCoveringGroups.exists_selected_constituent_equiv_finiteIndex_summand
    - Langlands.RealCoveringGroups.exists_simpleJointTypeSubquotient_of_surjective_pullback
    - Langlands.RealCoveringGroups.isUnitarizableDistinguishedConstituent_iff_of_equiv
source:
  spans:
    - artifact: abptv-unitary-shimura-2007
      locator: Product decomposition used in equations (8.2)(b) and (8.3)(b), pp. 725–726
---

# Irreducibility of External Tensor Products

For the prescribed product inducing representation, pointwise evaluation maps a pure tensor of smooth induced functions to the tensor of their values followed by the equivalence of inducing coefficients. The image is compact-finite because each factor lies in a finite-dimensional invariant subspace and the map commutes with compact translation. Separation by coordinate evaluations proves injectivity. The derivative is the sum of the factor derivatives composed with the corresponding tangent projections, by the manifold chain rule for the coordinate functions and the differential of a continuous multilinear map. The resulting joint intertwiner realizes the tensor of the distinguished subquotients in the product representation.

The assertion for two factors is the case $`I=\lbrace1,2\rbrace`$ of the finite product. The [earlier proofs](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/08_real_parameters/tensor_product_irreducibility.md) also treat this case separately.

**Lemma.** Let $`U,V`$ be vector spaces over a field $`k`$, with $`V\ne0`$.
Let $`(T_i)_{i\in I}`$ be a family of endomorphisms of $`U`$, and let
$`(a_i)_{i\in I}`$ be a family of elements of $`k`$. A nonzero common
eigenvector of the endomorphisms $`T_i\otimes 1`$ of $`U\otimes_k V`$
with eigenvalues $`a_i`$ exists if and only if a nonzero common
eigenvector of the endomorphisms $`T_i`$ with eigenvalues $`a_i`$ exists.

**Proof.** Choose a basis $`(v_j)_{j\in J}`$ of $`V`$. Write a nonzero
tensor as the finite sum $`\sum_j u_j\otimes v_j`$. For each $`i`$, the
eigenvector equation is equivalent to $`T_i u_j=a_i u_j`$ for every $`j`$.
At least one coefficient $`u_j`$ is nonzero. Conversely, if $`u`$ is a
nonzero common eigenvector of the $`T_i`$, then $`u\otimes v_j`$ has the
required eigenvalues for any $`j\in J`$. $`\square`$

**Proposition (representations of a product).** Let $`G`$ and $`H`$ be groups. The external tensor of finite-dimensional irreducible complex representations of $`G`$ and $`H`$ is irreducible. Conversely, if $`V`$ is irreducible and finite dimensional for $`G\times H`$, then for each irreducible subrepresentation $`U\subseteq V|_G`$ there is a $`G\times H`$-isomorphism

$$
U\otimes\mathrm{Hom}_G(U,V)\longrightarrow V,\qquad u\otimes a\longmapsto a(u),
$$

and the multiplicity space is irreducible for $`H`$ acting by postcomposition. Such a $`U`$ exists. If $`G,H`$ are Lie groups and $`V`$ is smooth, both factors are smooth.

**Proof.** Schur's lemma and the density theorem identify the image of $`\mathbb C[G]`$ on a finite-dimensional simple $`U`$ with $`\mathrm{End}_{\mathbb C}(U)`$. The same holds for $`H`$. Thus the two images generate the full endomorphism algebra of the external tensor, proving irreducibility.

For the converse choose a nonzero $`G`$-invariant subspace of least dimension, or use any prescribed simple $`U`$. The sum of the $`G`$-submodules isomorphic to $`U`$ is $`H`$-stable and nonzero, hence is all of $`V`$. It is semisimple and isotypic. On a decomposition into copies of $`U`$, Schur's lemma identifies evaluation with the displayed isomorphism. Tensoring a nonzero proper $`H`$-submodule of the multiplicity space with $`U`$ would contradict irreducibility of $`V`$. For smoothness, embed either factor by tensoring with a fixed nonzero vector in the other. A linear left inverse to the embedding expresses its orbit maps through the smooth orbit maps in $`V`$. $`\square`$

**Corollary (a prescribed factor).** Every irreducible complex representation of a finite product of finite groups is a tensor of irreducible factor representations. Let $`q:\prod_i M_i\to M`$ be a homomorphism from such a product, and let $`\delta`$ be a finite-dimensional complex representation of $`M`$. Every irreducible constituent of the restriction of $`\delta\circ q`$ to a prescribed $`M_j`$ extends to an irreducible tensor summand of $`\delta\circ q`$. Each tensor factor embeds in the restriction to its coordinate, and the summand admits an equivariant retraction. If $`\delta`$ is nonzero, such a summand exists without prescribing a factor.

**Proof.** Apply the product proposition successively, separating one coordinate at a time. For the empty product the irreducible representation is the scalar line. For the prescribed factor, Maschke's theorem decomposes $`\delta\circ q`$ into irreducible summands. Project an embedding of the given $`M_j`$-type to a summand on which the projection is nonzero. The resulting map is injective by simplicity. Apply the product proposition with $`M_j`$ first to obtain that very type as the $`j`$th tensor factor. Projection onto the chosen summand gives the retraction. Tensoring with fixed nonzero vectors in all other coordinates embeds each remaining factor in its restriction. A nonzero pullback has an irreducible summand by the same decomposition. $`\square`$

**Lemma (change of tensor factors).** Let $`G_i`$ be monoids acting on vector spaces $`V_i,W_i`$
over a field $`k`$, for $`i`$ in a finite set $`I`$. If $`f_i:V_i\to W_i`$ is equivariant for each
$`i`$, then $`\bigotimes_i f_i`$ intertwines the external tensor actions, also after pullback by any
homomorphism $`G\to\prod_i G_i`$. Injections, retractions and isomorphisms are preserved.

**Proof.** The action of $`(g_i)_i`$ sends $`\bigotimes_i v_i`$ to $`\bigotimes_i g_iv_i`$.
Equivariance and composition follow on these spanning tensors. Injections of vector spaces
admit linear left inverses. Tensoring the left inverses proves injectivity. Separating a chosen
factor from its complement gives an equivariant tensor decomposition by the same formula.
A nonzero irreducible trivial factor is a scalar line and can be removed by scalar
multiplication. $`\square`$

**Corollary (Cartan coordinates).** Suppose $`M_i`$ is the finite Cartan group of a compact
factor $`K_i`$ and of an inducing group $`B_i`$. Let $`\mu_i|_{M_i}\simeq\delta_i`$ be given. If the
inducing logarithm vanishes on $`M_i`$ and the Cartan projection restricts to its identity, the
two product representations agree there under the tensor of these isomorphisms. Any split
inclusion of the inducing Cartan tensor therefore gives a split inclusion of the compact
Cartan tensor. When the ambient Cartan map is the product of commuting factor maps, each
factor occurrence is an occurrence for the given coordinate homomorphism.

**Proof.** Restriction eliminates the exponential in the normalized action. Apply the tensor
lemma to the prescribed-factor corollary, choosing common linear coordinates by the tensor
isomorphism. The product Cartan map composed with a coordinate inclusion is the given factor
map. In the corresponding compact orbit realization an equivariant map with value $`a`$ at the
identity has value $`a(\mu(k)v)`$ at $`k`$ on $`v`$, by right translation. $`\square`$

**Lemma.** Let $`A`$ be a unital complex algebra and $`V`$ a simple
left $`A`$-module. Let $`K`$ be a group acting on $`V`$ via a
homomorphism $`K\to A^\times`$. If $`U`$ is a complex representation
of $`K`$ such that $`\dim_{\mathbb C}\mathrm{Hom}_K(U,V)=1`$,
then every $`A`$-linear endomorphism of $`V`$ acts by a complex scalar.

**Proof.** Fix $`0\ne i\in\mathrm{Hom}_K(U,V)`$ and
$`f\in\mathrm{End}_A(V)`$. The map $`f\circ i`$ is $`K`$-equivariant,
so $`f\circ i=c i`$ for some $`c\in\mathbb C`$. The kernel of
$`f-c\thinspace\mathrm{id}_V`$ is an $`A`$-submodule containing the nonzero image
of $`i`$. Simplicity gives $`f=c\thinspace\mathrm{id}_V`$. $`\square`$

**Proposition (simplicity of a finite tensor).** Let $`V_i`$ be nonzero simple modules over unital
complex algebras $`A_i`$, indexed by a finite set $`I`$. Suppose that
$`\mathrm{End}_{A_i}(V_i)=\mathbb C\mathrm{id}`$ for all but at most one $`i`$. Every
complex subspace of $`\bigotimes_{i\in I}V_i`$ stable under the separate $`A_i`$ is zero or the
whole tensor.

**Proof.** The empty tensor is a line. Otherwise designate one coordinate $`j`$ so that all other
endomorphism algebras are scalar. Expand a nonzero vector $`x`$ of an invariant subspace in tensor
products of basis vectors in the coordinates $`i\ne j`$, with coefficients in $`V_j`$. Choose a
basis tuple with nonzero coefficient $`v`$. For each $`i\ne j`$, the Jacobson density theorem gives
an element of $`A_i`$ acting, on the finitely many basis vectors occurring in $`x`$, as projection
onto the basis vector of the chosen tuple. Successive application of these elements isolates
that tuple tensored with $`v`$. Each of its factors generates its simple module. Acting separately
in all coordinates therefore spans the whole tensor. $`\square`$

**Corollary (simple subquotients and their compact types).** For each $`i`$, let $`S_i\subseteq M_i`$ be a submodule with simple quotient $`Q_i`$ for a group $`K_i`$ and a complex Lie algebra
$`\mathfrak g_i`$ acting jointly. Suppose each $`Q_i`$ contains a compact type $`U_i`$, and that all
but at most one of these types have multiplicity one. Give the tensor product the action of
$`\prod_i K_i`$ and the sum of the infinitesimal actions in the separate coordinates. The latter
can also be pulled back by any surjection $`\mathfrak g\to\prod_i\mathfrak g_i`$. If $`\bigotimes_i M_i`$ embeds equivariantly in $`M`$, then $`\bigotimes_i Q_i`$ is a simple subquotient of $`M`$
containing the tensor compact type $`\bigotimes_i U_i`$.

**Proof.** Invariance under the product compact group and the surjective infinitesimal action
gives invariance under each [[node:unitary_shimura.joint_action_algebra|joint action algebra]] in its own coordinate. The preceding
scalar-endomorphism lemma applies to every factor with a multiplicity-one type. The tensor is
simple by the proposition. Tensoring the inclusions $`S_i\hookrightarrow M_i`$ and the surjections
$`S_i\to Q_i`$ gives an injection and a surjection over $`\mathbb C`$. Both intertwine the actions,
as is seen on pure tensors. The image of $`\bigotimes_i S_i`$ in $`M`$ is the required numerator.
The tensor of the compact-type inclusions is injective and gives the asserted occurrence. In
particular, for two factors a multiplicity-one type in the first factor suffices. $`\square`$

**Proposition (normalization on a product).** Let $`P:\prod_{i\in I} B_i\to B`$ be a homomorphism
for finite $`I`$. For $`B`$ fix a finite Cartan projection $`m:B\to M`$, a complex representation
$`\delta`$ of $`M`$, an additive logarithm $`\ell:B\to\mathfrak a`$, a complex parameter $`\nu`$ and
a positive-root half-sum $`\rho`$ on $`\mathfrak a`$. Use subscripts $`i`$ for the corresponding
factor data. Suppose there are linear maps $`d_i:\mathfrak a_i\to\mathfrak a`$ such that

$$
 \ell(P(b))=\sum_i d_i\ell_i(b_i),\qquad
 (\nu+\rho)\circ d_i=\nu_i+\rho_i .
$$

Every intertwiner between the external tensor action $`\bigotimes_i(\delta_i\circ m_i)`$ and
$`\delta\circ m\circ P`$, in either direction, intertwines the corresponding normalized
actions. Equivariant retractions and their underlying linear maps are therefore preserved.

**Proof.** The normalized action on $`B`$ is
$`b\mapsto\exp((\nu+\rho)(\ell(b)))\thinspace\delta(m(b))`$. On a pure tensor the product of the
factor exponentials is the ambient exponential by the two displayed identities. Removing this
common scalar leaves the given Cartan intertwining identity. Pure tensors span. For trivial
scalar coefficients, multiplication $`\bigotimes_i\mathbb C\simeq\mathbb C`$ gives both the
normalized equivalence and the equivalence of trivial compact actions. $`\square`$

**Lemma (verification on the factors).** Write $`p_i`$ for the restriction of $`P`$ to $`B_i`$.
Suppose $`M`$ is discrete, $`m,p_i`$ are continuous and $`m_i`$ retracts the inclusion of $`M_i`$
with connected kernel. Then $`m\circ p_i`$ factors through $`m_i`$ by its restriction to $`M_i`$.
Suppose further that $`B_i`$ has finitely many components and its Lie algebra, under the given
faithful infinitesimal realization, is spanned by a split Cartan and its positive root spaces.
For smooth vector characters $`\ell\circ p_i`$ and $`d_i\circ\ell_i`$, equality of differentials
on the Cartan implies equality of the characters.

**Proof.** The continuous map to $`M`$ kills the connected kernel, and each element is the product
of a kernel element and its Cartan projection. The differentials of vector characters annihilate
brackets. Every positive root space belongs to the derived algebra since for a root vector $`X`$
one has $`[H,X]=\alpha(H)X`$ with suitable $`\alpha(H)\ne0`$. The difference of the two characters
has zero differential, so vanishes on the identity component. Its image factors through a finite
group in a real vector space and is zero. Multiplicativity of the projections and additivity of
the logarithms extend these coordinate formulas to the entire product. $`\square`$

**Corollary (restriction of the half-sums).** Write $`\mathfrak b_i=\mathrm{Lie}(B_i)`$
and $`\mathfrak b=\mathrm{Lie}(B)`$. Suppose the coordinate Lie maps have independent,
commuting images spanning $`\mathfrak b`$ and are injective. Suppose the logarithm identity of
the proposition holds, each $`D_i=d_e\ell_i`$ is surjective, and
$`2\rho\circ d_e\ell=\mathrm{tr}(\mathrm{ad}_{\mathfrak b})`$, with the
corresponding identity for every factor. Then $`\rho\circ d_i=\rho_i`$ for every $`i`$.
The proposition applies at the restricted parameters $`\nu_i=\nu\circ d_i`$.

**Proof.** The sum of the coordinate maps is a Lie algebra isomorphism
$`\bigoplus_i\mathfrak b_i\simeq\mathfrak b`$. For a vector $`X`$ in the $`i`$th factor, its adjoint
operator vanishes on every other factor. Trace and the differentiated logarithm identity give
$`2\rho(d_iD_i X)=2\rho_i(D_i X)`$. Surjectivity of $`D_i`$ gives the result. It suffices that
$`D_i`$ supply all coordinates on the preimage of the split Cartan. In particular, when $`P`$ is a
local diffeomorphism, its differential identifies the product Lie algebra with $`\mathfrak b`$,
and the coordinate differential identities follow by the chain rule. This includes binary
products. $`\square`$

**Proposition (the pointwise tensor of induced functions).** Let $`i`$ range over a finite set.
For each $`i`$ let $`B_i\to G_i`$ be a group homomorphism and $`\sigma_i`$ a complex representation on
$`V_i`$. Denote by $`F_i`$ the functions satisfying $`f_i(bg)=\sigma_i(b)f_i(g)`$, where $`b`$ acts on
$`G_i`$ through the specified homomorphism. There is an injective linear map into the
corresponding space on $`\prod_i G_i`$, given by

$$
J\negthinspace\left(\bigotimes_i f_i\right)((x_i)_i)=\bigotimes_i f_i(x_i).
$$

It intertwines right translations. For real Lie groups with smooth product projections and
inclusions and finite-dimensional coefficients, it restricts to the smooth compact-finite spaces
and intertwines the complexified infinitesimal actions. A linear equivalence of the
finite-dimensional tensor coefficient space transports these assertions to the new coefficients.

**Proof.** Multilinearity defines $`J`$ and covariance holds coordinatewise. Every tensor lies
in the image of a tensor product of finite-dimensional subspaces of the factors $`F_i`$. On
each such subspace, the linear functionals obtained by composing the evaluations with
linear functionals on their targets separate vectors. Their span is the whole dual by
finite-dimensional duality. A basis of each dual can therefore be chosen from these
functionals. The external products of the basis elements span the dual of the tensor
product. If every product evaluation of the given tensor vanishes, the tensor in the
finite-dimensional product pairs to zero with this full dual and is zero. This proves
injectivity. Translation equivariance is the covariance identity. The multilinear tensor map
on the finite-dimensional coefficient spaces is smooth. A pure tensor of functions in
finite-dimensional compact-invariant spaces lies in the image of their tensor product,
which is finite-dimensional and invariant. Linearity gives smoothness and compact finiteness
on the whole source. $`\square`$

For a real tangent vector $`X`$ in the product let $`X_i`$ be its image under the differential of
the $`i`$th projection and let $`D_X`$ denote differentiated right translation. The multilinear
product rule gives

$$
D_XJ(\otimes_i f_i)(x)=
\sum_j f_1(x_1)\otimes\cdots\otimes D_{X_j}f_j(x_j)\otimes\cdots\otimes f_n(x_n),
$$

after ordering the factors. The assertion is independent of the order. Complex linearity gives
the complexified action. $`\square`$

**Corollary (distinguished product constituents).** Let $`Q_i`$ be distinguished simple
subquotients of smooth compact-finite induced modules, containing their specified compact types
$`U_i`$ with multiplicity one. Then the induced module of the product contains a simple
subquotient isomorphic to $`\bigotimes_i Q_i`$ with compact type $`\bigotimes_i U_i`$.

**Proof.** The complexified product tangent algebra maps onto the product of the complexified
factor algebras because scalar extension commutes with finite direct sums. Apply the
simple-subquotient corollary with the injection $`J`$. More generally, any equivariant injection
carries a given simple subquotient to the quotient of the image of its numerator by the image of
its denominator. It preserves the specified compact-type occurrence. $`\square`$

**Lemma (surjective pullback).** Let $`p:K'\to H`$ and $`t:\mathfrak g'\to\mathfrak g`$ be
surjective group and complex Lie algebra homomorphisms. Pullback identifies the jointly
invariant subspaces of any $`(\mathfrak g,H)`$-module $`V`$ with those of its pullback. It
identifies their subquotients and preserves simplicity. For an $`H`$-representation $`U`$, it
also identifies the intertwiners from $`U`$ with the intertwiners from $`p^*U`$.

**Proof.** The images of both actions as operators on $`V`$ are unchanged. The same holds on any
invariant subspace and quotient. Equivariance for $`K'`$ is equivalent to equivariance for $`H`$
by surjectivity. An isomorphism of ambient modules transports the numerator and denominator
and induces the stated identification on subquotients. $`\square`$

**Proposition (finite-index restriction and a selected summand).** Let $`Q=S/N`$ be a simple
subquotient of a $`(\mathfrak g,K)`$-module $`V`$, and let $`H\le K`$ have finite index. Assume
the compact action conjugates the infinitesimal action according to the given action of $`K`$
on $`\mathfrak g`$. Pull back the restricted actions by the surjections of the lemma. Write
$`W`$ for a joint direct summand in this pullback of $`V`$, and let $`U`$ be a $`K'`$-type. Suppose a
compact intertwiner $`a:U\to S`$ has image in $`W`$ and nonzero composite with $`S\to Q`$.
If $`U`$ determines a unique simple subquotient of $`W`$ up to joint isomorphism, that
subquotient embeds in the pullback of $`Q|_H`$.

**Proof.** By finite-index semisimplicity for compatible actions, $`Q|_H`$ is a finite direct
sum of simple joint modules. Project $`U\to Q`$ onto a summand $`Q_1`$ on which the composite is
nonzero. The pullback of $`Q_1`$ remains simple by the lemma. The restriction of the projection
$`S\to Q_1`$ to $`S\cap W`$ therefore surjects, as its image contains the nonzero image of $`U`$.
Thus $`Q_1`$ occurs as a subquotient of $`W`$ with the prescribed type. Uniqueness identifies it
with the distinguished subquotient, and its inclusion in $`Q|_H`$ gives the embedding. The same
intersection argument applies directly to any simple target of a map out of $`S`$. $`\square`$

**Corollary.** If $`U`$ is an $`H`$-type occurring in $`Q|_H`$ and determines a unique simple
subquotient of $`V|_H`$, every simple subquotient of $`V|_H`$ containing $`U`$ embeds in $`Q|_H`$.
The same assertion holds after surjective pullback. For isomorphisms of the compact groups and
of the real Lie algebras, a compatible complex-linear isomorphism of the ambient modules
preserves unitarizability of corresponding distinguished constituents.

**Proof.** Project the given occurrence in $`Q|_H`$ onto a simple summand where it is nonzero.
The summand is a subquotient of $`V|_H`$ since the projection composes with $`S\to Q`$. Uniqueness
gives the asserted embedding, and the lemma gives its pullback. Under isomorphisms the positive
definite Hermitian form transports through the quotient isomorphism in either direction. Its
compact invariance and skew-adjointness for the real Lie algebra transport as well. $`\square`$

**Proposition (compact rotations on a finite product).** Suppose each compact Lie group $`K_i`$
is generated by specified smooth one-parameter rotations. For a finite-dimensional smooth
complex representation $`\mu_i`$, level at most $`c\ge0`$ means that every eigenvalue of
$`\mathrm i\thinspace d\mu_i(r'(0))`$ for these rotations has absolute value at most $`c`$. The coordinate
rotations generate $`\prod_iK_i`$. If all $`\mu_i`$ have level at most $`c`$, their external tensor
is smooth on the product and has level at most $`c`$ on the coordinate rotations.

**Proof.** The generated subgroup contains each coordinate group and hence the product.
In tensor bases the matrix coefficients are products of smooth functions of the coordinates.
For a rotation in factor $`i`$, its imaginary differential acts as the differential on that
factor tensored with the identity. The common-eigenvector lemma, applied to one operator,
gives the bound when the complementary tensor is nonzero. A zero tensor has no eigenvalues.
Reversal of a rotation changes the sign of the differential and preserves the bound. $`\square`$

**Corollary (extension from the finite Cartan).** Let $`p:K'\to K`$ be smooth. Suppose
$`i':M'\to K'`$, $`i:M\to K`$ and $`q:M'\to M`$ satisfy $`pi'=iq`$. Suppose $`K'`$ is generated by
rotations $`r`$ with $`r(4\pi)=1`$ and $`r(\pi)\in i'(M')`$. Let $`\mu`$ and $`\kappa`$ be smooth
finite-dimensional compact representations such that $`\mu`$ and $`p^*\kappa`$ have level at most
$`1/2`$ on these rotations. An embedding $`a:\mu|_{M'}\hookrightarrow q^*(\kappa|_M)`$
intertwines $`K'`$. If $`\mu|_{M'}`$ is irreducible, then $`\mu`$ occurs with multiplicity one in
the smooth compact coinduction from $`\mu|_{M'}`$. These assertions apply to the product of
factor types when $`p`$ carries its generating rotations to ambient rotations up to orientation.

**Proof.** On a $`4\pi`$-periodic rotation the level bound permits only the weights
$`-1/2,0,1/2`$. Their characters take distinct values at $`\pi`$. Intertwining $`r(\pi)`$ thus
intertwines all $`r(t)`$, and generation proves the assertion. The product bound follows from
the proposition. Frobenius reciprocity identifies the indicated multiplicity space with
$`\mathrm{End}_{M'}(\mu|_{M'})=\mathbb C`$. In the compact orbit realizations the
intertwining identity is $`\kappa(p(k'))a(u)=a(\mu(k')u)`$ for every $`k',u`$. $`\square`$

**Corollary (occurrence in the selected summand).** In the injective compact realization of
a pullback by equivariant functions, suppose the original compact occurrence evaluates to
the identity and the included product occurrence evaluates to its Cartan inclusion. For an
irreducible original type of multiplicity one, the prescribed compact embedding lifts to the
numerator of any subquotient containing it. After composition with the compact product
inclusion its image belongs to the selected summand. If both the occurrence in the original
quotient and the product inclusion are injective, the resulting occurrence there is injective.

**Proof.** In the locally finite semisimple compact representation, lift the occurrence through
the numerator onto the quotient. Its inclusion in the ambient module is a nonzero scalar
multiple of the prescribed embedding, by multiplicity one. Rescale the lift. The resulting
product map and the included product occurrence agree at the identity, hence everywhere by
compact Frobenius reciprocity and injectivity of the realization. The composite into the
quotient is injective under the stated hypotheses. $`\square`$

For distinguished factor constituents, apply the pointwise tensor injection and the simple
subquotient corollary to their numerators and quotient maps. The selected tensor type occurs
in the resulting simple quotient. By the tensor criterion for invariant Hermitian forms, this
quotient is unitarizable exactly when all its factor constituents are unitarizable. Transport
through a compact-type equivalence preserves the occurrence. [Tensor product unitarity](tensor_product_unitarity.md).

The reference edition records the separate orbit maps and the multiplicity-one calculation for the compact tensor embedding. [exists_compactEmbedding_and_multiplicity_one_of_cartan_summand](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/LeviProductCompactOccurrence.lean#L198) · [exists_compactEmbedding_of_piCartan_summand](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/LeviPiProductCompactType.lean#L24) · [exists_splitPiCompactCartan_of_factor_equivs](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/FiniteCartanPiFactorOccurrence.lean#L155).

The separate specialization to this case is recorded in the reference edition. [exists_sphericalLeviProduct_inducing_scalarEquiv](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/LeviSphericalProductCoefficients.lean#L40) · [externalPiTensorProduct_trivial_scalarEquiv](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/LeviSphericalProductCoefficients.lean#L17).

The separate comparison is recorded in the reference edition. [exists_smoothPiTensorProducts_with_common_cartan](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/LeviPiProductCompactSmooth.lean#L88).

The reference edition records the separate assertions. [closure_productCompactRotations_eq_top](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/LeviProductCompactSpectrum.lean#L187) · [exists_smooth_externalTensorProduct_rotation_bound](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/LeviProductCompactSpectrum.lean#L144) · [hasEigenvalue_externalTensorProduct_right_rotation](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/LeviProductCompactSpectrum.lean#L107).

The comparison for a rotation in a single factor applies the coordinate eigenvalue criterion directly in (8.2)(b). The independent tensor equivalence and rotation comparison are recorded in the reference edition. [hasEigenvalue_externalPiTensorProduct_factor_rotation](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/LeviPiProductCompactSpectrum.lean#L26) · [externalPiTensorProductCongr](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/ExternalPiTensorDecomposition.lean#L66).

The differentials of the coordinate projections are jointly injective. Equality of the projected tangent vectors gives equality of the projected one-parameter subgroups, and differentiation at zero gives equality of their generators. The bracket with a vector from one factor therefore factors through that coordinate. Cycling its inclusion and projection gives the adjoint trace on that factor. The reference edition contains the corresponding sum formulas. [positiveRootSum_restrict_of_pi_logarithmic_traces](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/NormalizedInducingPiProduct.lean#L131) · [trace_ad_lieEquiv_pi](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/NormalizedInducingPiProduct.lean#L97).

The original [embedding of the selected constituent](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/DistinguishedFiniteIndexEmbedding.lean#L219) follows by composing the equivalence with the inclusion of the summand.

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/08_real_parameters/tensor_product_irreducibility.md) includes supplementary proofs for this entry.
