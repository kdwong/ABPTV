---
id: unitary_shimura.tensor_product_irreducibility
title: Irreducibility of External Tensor Products
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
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
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.TensorProductIrreducibility
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.PiTensorProductIrreducibility
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.TensorProductDistinguishedSubquotient
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedInducingProduct
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedInducingPiProduct
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviSphericalProductCoefficients
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteLeviBorelNormalization
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ExternalPiTensorDecomposition
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteCartanProductConstituents
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviCartanConjugateConstituents
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.IsotypicEvaluation
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ExternalTensorGroupDecomposition
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ExternalTensorGroupIrreducibility
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ExternalTensorCommonEigenvector
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothExternalTensorGroupDecomposition
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorIntertwining
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ExternalTensorTrivialFactor
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteCartanPiProductConstituents
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteCartanPiFactorOccurrence
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalBorelLogarithmComparison
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductBorelLogarithms
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CoinducedProduct
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CoinducedPiProduct
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CoinducedPiProductSmooth
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CoinducedPiProductDifferential
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CoinducedPiProductLieAction
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.PiTensorProductJointAction
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.PiTensorProductJointSubquotient
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CoinducedPiProductDistinguished
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviChosenProductConstituent
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedFiniteIndexEmbedding
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.JointSubquotientDescent
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductCompactOccurrence
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductCompactSpectrum
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviPiProductCompactSmooth
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviPiProductCompactSpectrum
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductCompactType
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviPiProductCompactType
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductConstituentEmbedding
  declarations:
    - Langlands.RealCoveringGroups.exists_equiv_coveredCartan_constituents_of_conj
    - Langlands.RealCoveringGroups.exists_equiv_factorCartan_constituents_of_lifted_conj
    - Langlands.RealCoveringGroups.factorSubgroups_eq_comap_of_product_covering
    - Langlands.RealCoveringGroups.exists_factorSubgroup_maps_of_product_covering
    - Langlands.RealCoveringGroups.exists_injective_compact_lift_of_multiplicity_one
    - Langlands.RealCoveringGroups.exists_distinguishedJointNumerator_lift_of_occurrence
    - Langlands.RealCoveringGroups.exists_compactEmbedding_and_multiplicity_one_of_cartan_summand
    - Langlands.RealCoveringGroups.exists_compactExtension_of_cartanEmbedding
    - Langlands.RealCoveringGroups.hasEigenvalue_externalTensorProduct_left_rotation
    - Langlands.RealCoveringGroups.hasEigenvalue_externalTensorProduct_right_rotation
    - Langlands.RealCoveringGroups.exists_commonEigenvector_tensor_id_iff
    - Langlands.RealCoveringGroups.irreducible_externalTensorProduct
    - Langlands.RealCoveringGroups.isSmoothFiniteRepresentation_externalPiTensorProduct
    - Langlands.RealCoveringGroups.exists_smoothPiTensorProducts_with_common_cartan
    - Langlands.RealCoveringGroups.hasEigenvalue_externalPiTensorProduct_factor_rotation
    - Langlands.RealCoveringGroups.exists_smooth_externalTensorProduct_rotation_bound
    - Langlands.RealCoveringGroups.closure_productCompactRotations_eq_top
    - Langlands.RealCoveringGroups.closure_piCompactRotations_eq_top
    - Langlands.RealCoveringGroups.exists_compactEmbedding_of_productCartan_summand
    - Langlands.RealCoveringGroups.exists_compactEmbedding_of_piCartan_summand
    - Langlands.RealCoveringGroups.exists_normalizedPiProduct_orbit_with_evaluation
    - Langlands.RealCoveringGroups.exists_compactLift_in_inducingSummand_of_evaluation
    - Langlands.RealCoveringGroups.IsSimpleJointTypeSubquotient.of_common_compact_occurrence
    - Langlands.RealCoveringGroups.endomorphism_isScalar_of_multiplicity_one
    - Langlands.RealCoveringGroups.eq_bot_or_eq_top_of_tensor_invariant
    - Langlands.RealCoveringGroups.piTensorFactorAlgHom
    - Langlands.RealCoveringGroups.eq_bot_or_eq_top_of_piTensorProduct_invariant
    - Langlands.RealCoveringGroups.eq_bot_or_eq_top_of_externalTensorProduct
    - Langlands.RealCoveringGroups.IsSimpleJointTypeSubquotient
    - Langlands.RealCoveringGroups.IsSimpleJointTypeSubquotient.of_injective_intertwiner
    - Langlands.RealCoveringGroups.exists_jointAction_simpleSubquotient_externalTensorProduct
    - Langlands.RealCoveringGroups.exists_jointAction_simpleSubquotient_of_externalTensorProduct_embedding
    - Langlands.RealCoveringGroups.normalizedInducingRepresentation_product_intertwines
    - Langlands.RealCoveringGroups.exists_normalizedInducingRepresentation_product_split_of_cartan_maps
    - Langlands.RealCoveringGroups.exists_externalTensorProduct_equiv_of_irreducible
    - Langlands.RealCoveringGroups.isotypicComponent_eq_top_of_multiplicityEvaluation_surjective
    - Langlands.RealCoveringGroups.isSemisimpleModule_of_multiplicityEvaluation_surjective
    - Langlands.RealCoveringGroups.exists_externalTensorProduct_equiv_of_finiteDimensional_irreducible
    - Langlands.RealCoveringGroups.exists_irreducible_externalTensorProduct_factors
    - Langlands.RealCoveringGroups.exists_smooth_irreducible_externalTensorProduct_factors
    - Langlands.RealCoveringGroups.tensorIntertwiningMapComp
    - Langlands.RealCoveringGroups.tensorIntertwiningMapComp_injective
    - Langlands.RealCoveringGroups.exists_tensorEquiv_comp_of_trivial_left
    - Langlands.RealCoveringGroups.exists_split_externalTensorProduct_of_left_constituent
    - Langlands.RealCoveringGroups.exists_split_externalTensorProduct_of_cartan_pullback
    - Langlands.RealCoveringGroups.exists_externalPiTensorProduct_equiv_of_irreducible
    - Langlands.RealCoveringGroups.exists_split_externalPiTensorProduct_of_cartan_pullback
    - Langlands.RealCoveringGroups.exists_cartanFactorEmbedding_of_piTensor_summand
    - Langlands.RealCoveringGroups.exists_split_externalPiTensorProduct_of_nonzero_cartan_pullback
    - Langlands.RealCoveringGroups.exists_splitPiCartanTensor_with_factor_embeddings
    - Langlands.RealCoveringGroups.exists_splitPiCompactCartan_of_factor_equivs
    - Langlands.RealCoveringGroups.normalizedInducingPiProduct_comp_cartan
    - Langlands.RealCoveringGroups.originalBorel_vectorCharacter_comp_eq_of_cartan_differentials
    - Langlands.RealCoveringGroups.surjective_mfderiv_of_cartan_coordinates
    - Langlands.RealCoveringGroups.vectorCharacter_noncommPiCoprod_toAdd
    - Langlands.RealCoveringGroups.compactCartanRetraction_comp_eq_of_connected_ker
    - Langlands.RealCoveringGroups.trace_ad_lieEquiv_prod
    - Langlands.RealCoveringGroups.externalPiTensorProduct
    - Langlands.RealCoveringGroups.externalPiTensorProduct_trivial_scalarEquiv
    - Langlands.RealCoveringGroups.exists_sphericalLeviProduct_inducing_scalarEquiv
    - Langlands.RealCoveringGroups.exists_factorLieLinearEquiv_of_independent_ranges
    - Langlands.RealCoveringGroups.trace_ad_lieEquiv_pi
    - Langlands.RealCoveringGroups.positiveRootSum_restrict_of_pi_logarithmic_traces
    - Langlands.RealCoveringGroups.positiveRootSum_restrict_of_product_covering_logarithmic_traces
    - Langlands.RealCoveringGroups.exists_normalizedInducingRepresentation_piProduct_split_of_cartan_maps
    - Langlands.RealCoveringGroups.exists_normalizedInducingRepresentation_piProduct_split_of_factor_maps
    - Langlands.RealCoveringGroups.splitFactorProductGroupEquiv
    - Langlands.RealCoveringGroups.externalPiTensorProduct_splitFactorEquiv
    - Langlands.RealCoveringGroups.externalPiTensorProductCongr
    - Langlands.RealCoveringGroups.normalizedInducingRepresentation_product_intertwines_of_logarithmic_traces
    - Langlands.RealCoveringGroups.normalizedInducingRepresentation_noncommCoprod_intertwines_of_logarithmic_traces
    - Langlands.RealCoveringGroups.coinducedProductIntertwiner
    - Langlands.RealCoveringGroups.coinducedProductIntertwiner_injective
    - Langlands.RealCoveringGroups.tensor_map_left_eq_zero_of_evaluations
    - Langlands.RealCoveringGroups.piTensor_map_eq_zero_of_evaluations
    - Langlands.RealCoveringGroups.coinducedPiProductIntertwiner
    - Langlands.RealCoveringGroups.coinducedPiProductIntertwiner_tprod
    - Langlands.RealCoveringGroups.coinducedPiProductIntertwiner_injective
    - Langlands.RealCoveringGroups.externalPiTensorProductMap
    - Langlands.RealCoveringGroups.exists_continuousPiTensorProduct_tprod
    - Langlands.RealCoveringGroups.coinducedPiProductIntertwiner_mem_kFiniteVectors
    - Langlands.RealCoveringGroups.exists_smoothFiniteCoinduced_piProduct_intertwiner
    - Langlands.RealCoveringGroups.rightTranslationDerivative_pointwisePiTensor_singleFactor
    - Langlands.RealCoveringGroups.rightTranslationDerivative_pointwisePiTensor_sum
    - Langlands.RealCoveringGroups.rightTranslationDerivative_pointwisePiTensor
    - Langlands.RealCoveringGroups.piTensorProductDifferential
    - Langlands.RealCoveringGroups.piTensorProductDifferential_tprod
    - Langlands.RealCoveringGroups.exists_differentiatedCoinduced_piProduct_intertwiner
    - Langlands.RealCoveringGroups.isSimpleModule_externalPiTensorProduct
    - Langlands.RealCoveringGroups.piTensorProductDifferential_intertwines
    - Langlands.RealCoveringGroups.exists_jointAction_simpleSubquotient_of_externalPiTensorProduct_embedding
    - Langlands.RealCoveringGroups.isSimpleJointTypeSubquotient_coinducedPiProduct
    - Langlands.RealCoveringGroups.exists_distinguishedPiProduct_constituent_with_unitarity_iff
    - Langlands.RealCoveringGroups.coinducedProductIntertwiner_mem_kFiniteVectors
    - Langlands.RealCoveringGroups.exists_jointEmbedding_of_distinguishedSubquotient_finiteIndex
    - Langlands.RealCoveringGroups.exists_jointEmbedding_of_selected_summand_finiteIndex
    - Langlands.RealCoveringGroups.exists_simpleJointTypeSubquotient_of_surjective_pullback
    - Langlands.RealCoveringGroups.exists_jointEmbedding_of_surjective_pullback_finiteIndex
    - Langlands.RealCoveringGroups.isUnitarizableDistinguishedConstituent_iff_of_equiv
source:
  spans:
    - artifact: abptv-unitary-shimura-2007
      locator: Product decomposition used in equations (8.2)(b) and (8.3)(b), pp. 725–726
---

# Irreducibility of External Tensor Products

**Supplementary results.** The additional analytic assertions on this page are used in independent comparisons of parabolic induction. Their original proofs are identified in the [reference edition](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/08_real_parameters/tensor_product_irreducibility.md).


**Lemma.** Let $U,V$ be vector spaces over a field $k$, with $V\ne0$.
Let $(T_i)_{i\in I}$ be a family of endomorphisms of $U$, and let
$(a_i)_{i\in I}$ be a family of elements of $k$. A nonzero common
eigenvector of the endomorphisms $T_i\otimes 1$ of $U\otimes_k V$
with eigenvalues $a_i$ exists if and only if a nonzero common
eigenvector of the endomorphisms $T_i$ with eigenvalues $a_i$ exists.

**Proof.** Choose a basis $(v_j)_{j\in J}$ of $V$. Write a nonzero
tensor as the finite sum $\sum_j u_j\otimes v_j$. For each $i$, the
eigenvector equation is equivalent to $T_i u_j=a_i u_j$ for every $j$.
At least one coefficient $u_j$ is nonzero. Conversely, if $u$ is a
nonzero common eigenvector of the $T_i$, then $u\otimes v_j$ has the
required eigenvalues for any $j\in J$. $\square$

**Proposition (representations of a product).** Let $G$ and $H$ be groups. The external tensor of finite-dimensional irreducible complex representations of $G$ and $H$ is irreducible. Conversely, if $V$ is irreducible and finite dimensional for $G\times H$, then for each irreducible subrepresentation $U\subseteq V|_G$ there is a $G\times H$-isomorphism
$$
U\otimes\operatorname{Hom}_G(U,V)\longrightarrow V,\qquad u\otimes a\longmapsto a(u),
$$
and the multiplicity space is irreducible for $H$ acting by postcomposition. Such a $U$ exists. If $G,H$ are Lie groups and $V$ is smooth, both factors are smooth.

**Proof.** Schur's lemma and the density theorem identify the image of $\mathbb C[G]$ on a finite-dimensional simple $U$ with $\operatorname{End}_{\mathbb C}(U)$. The same holds for $H$. Thus the two images generate the full endomorphism algebra of the external tensor, proving irreducibility.

For the converse choose a nonzero $G$-invariant subspace of least dimension, or use any prescribed simple $U$. The sum of the $G$-submodules isomorphic to $U$ is $H$-stable and nonzero, hence is all of $V$. It is semisimple and isotypic. On a decomposition into copies of $U$, Schur's lemma identifies evaluation with the displayed isomorphism. Tensoring a nonzero proper $H$-submodule of the multiplicity space with $U$ would contradict irreducibility of $V$. For smoothness, embed either factor by tensoring with a fixed nonzero vector in the other. A linear left inverse to the embedding expresses its orbit maps through the smooth orbit maps in $V$. $\square$

**Corollary (a prescribed factor).** Every irreducible complex representation of a finite product of finite groups is a tensor of irreducible factor representations. Let $q:\prod_i M_i\to M$ be a homomorphism from such a product, and let $\delta$ be a finite-dimensional complex representation of $M$. Every irreducible constituent of the restriction of $\delta\circ q$ to a prescribed $M_j$ extends to an irreducible tensor summand of $\delta\circ q$. Each tensor factor embeds in the restriction to its coordinate, and the summand admits an equivariant retraction. If $\delta$ is nonzero, such a summand exists without prescribing a factor.

**Proof.** Apply the product proposition successively, separating one coordinate at a time. For the empty product the irreducible representation is the scalar line. For the prescribed factor, Maschke's theorem decomposes $\delta\circ q$ into irreducible summands. Project an embedding of the given $M_j$-type to a summand on which the projection is nonzero. The resulting map is injective by simplicity. Apply the product proposition with $M_j$ first to obtain that very type as the $j$th tensor factor. Projection onto the chosen summand gives the retraction. Tensoring with fixed nonzero vectors in all other coordinates embeds each remaining factor in its restriction. A nonzero pullback has an irreducible summand by the same decomposition. $\square$

If the Cartan homomorphism is multiplication of the commuting factor
homomorphisms, its composition with each coordinate inclusion equals
the original factor homomorphism. Thus each chosen tensor factor occurs
in the restriction along that homomorphism.

The tensor of the Cartan equivalences for the chosen compact
representations transports the inclusion and its retraction to the
restriction of the compact tensor. The new inclusion is the old
inclusion composed with the tensor equivalence. On the product
Cartan the normalized inducing representation acts by this compact
restriction, since each factor logarithm vanishes there and the
Cartan retraction on each factor is the identity.

Choose linear coordinates for the inducing tensor. Composing those
coordinates with the Cartan tensor equivalence gives coordinates for
the compact tensor. The transported representations have equal
restrictions to the Cartan, and both remain smooth for smooth
coordinate projections. The identity on the common Cartan representation
gives a compact orbit
map in the smooth normalized product induction, with value $v$ at
the identity on a vector $v$. An inducing inclusion whose linear
map equals that of the compact lift therefore takes this value to
the image of $v$ under the compact lift.

Equivariant equivalences in each coordinate give the corresponding
equivariant equivalence of the external tensors. On pure tensors
the equivariance equality holds in every coordinate and therefore
extends linearly. In particular, equivalences between factor
compact Cartan restrictions and the chosen factor types identify
the two tensor Cartan actions.

For a finite family of smooth finite-dimensional compact types,
the external tensor is smooth on the product with smooth coordinate
projections. Choose a basis of each coefficient space. In the
indexed tensor basis, each orbit coordinate of a pure tensor is
a product of smooth factor orbit coordinates composed with the
projections. Every vector is a linear combination of pure tensors,
so every orbit map is smooth.

For a rotation supported in a single factor, separate that factor
from its complement in the indexed tensor. Every coefficient map
relative to a basis of the complementary tensor intertwines the
rotation with the factor rotation. Differentiation preserves
this equality for the imaginary infinitesimal actions. A nonzero
eigenvector has a nonzero coefficient, which is an eigenvector
in the chosen factor with the same eigenvalue.

Suppose each factor rotation has period $4\pi$, its half-turn lies
in the factor Cartan, and all the rotations in a factor generate
its compact group. The coordinate rotations then generate the
compact product, and their half-turns lie in the product Cartan.
The tensor compact type inherits the factor spectral bound.
If the compact product map carries these rotations into ambient
rotations up to orientation, the restricted original compact
type has the same bound. The compact occurrence theorem therefore
extends the Cartan embedding to the compact product with the same
underlying linear map. Its compact orbit lift and the original
orbit lift give the same values, upon inclusion, at the identity
and on the compact product. If the tensor Cartan restriction is
irreducible, the lifted tensor type has multiplicity one.

For two finite Cartan factors $M_1,M_2$ and a homomorphism $q:M_1\times M_2\to M$, the prescribed-factor corollary gives the split inclusion $\delta_1\otimes\delta_2\hookrightarrow\delta\circ q$ for any irreducible constituent $\delta_1$ of the first restriction. Its equivariant retraction and the occurrence of $\delta_2$ in the second restriction are the ones constructed above.

**Lemma.** Let \(A\) be a unital complex algebra and \(V\) a simple
left \(A\)-module. Let \(K\) be a group acting on \(V\) via a
homomorphism \(K\to A^\times\). If \(U\) is a complex representation
of \(K\) such that \(\dim_{\mathbb C}\operatorname{Hom}_K(U,V)=1\),
then every \(A\)-linear endomorphism of \(V\) acts by a complex scalar.

**Proof.** Fix \(0\ne i\in\operatorname{Hom}_K(U,V)\) and
\(f\in\operatorname{End}_A(V)\). The map \(f\circ i\) is \(K\)-equivariant,
so \(f\circ i=c i\) for some \(c\in\mathbb C\). The kernel of
\(f-c\,\mathrm{id}_V\) is an \(A\)-submodule containing the nonzero image
of \(i\). Simplicity gives \(f=c\,\mathrm{id}_V\). \(\square\)

**Proposition (simplicity of a finite tensor).** Let $V_i$ be nonzero simple modules over unital
complex algebras $A_i$, indexed by a finite set $I$. Suppose that
$\operatorname{End}_{A_i}(V_i)=\mathbb C\operatorname{id}$ for all but at most one $i$. Every
complex subspace of $\bigotimes_{i\in I}V_i$ stable under the separate $A_i$ is zero or the
whole tensor.

**Proof.** The empty tensor is a line. Otherwise designate one coordinate $j$ so that all other
endomorphism algebras are scalar. Expand a nonzero vector $x$ of an invariant subspace in tensor
products of basis vectors in the coordinates $i\ne j$, with coefficients in $V_j$. Choose a
basis tuple with nonzero coefficient $v$. For each $i\ne j$, the Jacobson density theorem gives
an element of $A_i$ acting, on the finitely many basis vectors occurring in $x$, as projection
onto the basis vector of the chosen tuple. Successive application of these elements isolates
that tuple tensored with $v$. Each of its factors generates its simple module. Acting separately
in all coordinates therefore spans the whole tensor. $\square$

**Corollary (simple subquotients and their compact types).** For each $i$, let $S_i\subseteq
M_i$ be a submodule with simple quotient $Q_i$ for a group $K_i$ and a complex Lie algebra
$\mathfrak g_i$ acting jointly. Suppose each $Q_i$ contains a compact type $U_i$, and that all
but at most one of these types have multiplicity one. Give the tensor product the action of
$\prod_i K_i$ and the sum of the infinitesimal actions in the separate coordinates. The latter
can also be pulled back by any surjection $\mathfrak g\to\prod_i\mathfrak g_i$. If $\bigotimes_i
M_i$ embeds equivariantly in $M$, then $\bigotimes_i Q_i$ is a simple subquotient of $M$
containing the tensor compact type $\bigotimes_i U_i$.

**Proof.** Invariance under the product compact group and the surjective infinitesimal action
gives invariance under each [[node:unitary_shimura.joint_action_algebra|joint action algebra]] in its own coordinate. The preceding
scalar-endomorphism lemma applies to every factor with a multiplicity-one type. The tensor is
simple by the proposition. Tensoring the inclusions $S_i\hookrightarrow M_i$ and the surjections
$S_i\to Q_i$ gives an injection and a surjection over $\mathbb C$. Both intertwine the actions,
as is seen on pure tensors. The image of $\bigotimes_i S_i$ in $M$ is the required numerator.
The tensor of the compact-type inclusions is injective and gives the asserted occurrence. In
particular, for two factors a multiplicity-one type in the first factor suffices. $\square$

**Lemma.** Let $j:B_1\times B_2\to B$ be a homomorphism of inducing
subgroups. For $i=1,2$, let $\delta_i$ be the finite Cartan representation
of $B_i$, regarded as a representation of $B_i$ by the finite Cartan
projection. Suppose $T$ intertwines the external tensor product of these
representations with the pullback of the finite Cartan action of $B$.
Suppose that the logarithm of $j(b_1,b_2)$ is the sum of the two factor
logarithms in the ambient split Cartan and that the ambient parameter
plus the positive-root half sum restricts to the corresponding sum on
each factor. Then $T$ also intertwines the normalized inducing
representations.

**Proof.** Evaluate the intertwining identity at $(b_1,b_2)$ on a pure
tensor. The scalar on the product side is the product of the two
exponentials. The logarithm and parameter identities make that product
the exponential on the ambient side. The remaining operators commute
with $T$ by the finite Cartan intertwining identity. Pure tensors span
the tensor product, which proves the assertion. $\square$

If the finite Cartan maps commute with the inducing projections
and the finite Cartan intertwiner has an equivariant retraction,
the same argument applies to the retraction. Both maps retain
their underlying linear maps under normalization, so their
composite is still the identity on the product representation.

**Lemma.** Let $p:B_i\to B$ be a smooth homomorphism of inducing
groups, with split logarithms $\ell_i$ and $\ell$. Suppose $B_i$
has finitely many connected components and its Lie algebra embeds
as a split Cartan and its positive root spaces. Assume the
infinitesimal linear realization of $B_i$ is faithful. If the
differentials of $\ell\circ p$ and $d\circ\ell_i$ agree on the
split Cartan, where $d$ is the linear map on Cartan coordinates,
then $\ell\circ p=d\circ\ell_i$.

**Proof.** Both differentials vanish on brackets and hence on
the positive root spaces. They agree on the entire Lie algebra.
Smooth vector characters on a Lie group with finitely many
components are determined by their differentials. $\square$

If the differential of an inducing logarithm gives the full
split Cartan coordinates on the inverse image of that Cartan,
then it is surjective. Under multiplication of any finite family
of commuting factor maps, the original logarithm equals the
sum of its restrictions, since it is additive on products.

**Lemma.** Let $m:B\to M$ and $m_i:B_i\to M_i$ be the finite
Cartan projections. Suppose that $m$ is continuous and $M$ is
discrete, that $m_i$ retracts the inclusion of $M_i$, and that
$m_i$ has connected kernel. If $p:B_i\to B$ is continuous and
the restriction of $m\circ p$ to the included $M_i$ is $p_M$,
then $m\circ p=p_M\circ m_i$.

**Proof.** The composite is constant on the connected kernel of
$m_i$ and takes the identity value there. Every $b\in B_i$ is a
product of an element of this kernel and the included $m_i(b)$.
Evaluation on this product gives the desired identity. $\square$

**Corollary.** In the comparison of normalized inducing actions
on $B_1\times B_2$, suppose that the smooth multiplication
homomorphism to $B$ has bijective differential. Suppose that
the logarithm is the sum of the factor logarithms in the ambient
coordinates and that the two factor logarithm differentials are
surjective. If on all three Lie algebras the positive-root sum
composed with the logarithm differential is the adjoint trace,
then the positive-root half sum restricts to the two factor half
sums. For the parameters obtained by restriction of the ambient
parameter, the finite Cartan intertwiner therefore intertwines
the normalized inducing actions.

**Proof.** The differential of multiplication carries the product
Lie bracket to the bracket on $\operatorname{Lie}(B)$. Thus its
adjoint operators are conjugate to the direct products of the
factor adjoint operators, and their traces add. For a tangent
vector supported in a single factor, differentiating the
logarithm identity gives precisely the image of that factor's
logarithm differential. Applying the trace identities to this
vector and using surjectivity proves equality of the root sums
on that factor's Cartan. The preceding normalization lemma
applies to the resulting parameter and half-sum identities.
$\square$

**Corollary.** Suppose that the finite Cartan retractions, inducing
logarithms and positive-root half-sums satisfy the product
normalization identities for a finite family of factors. For trivial
scalar Cartan coefficients, the tensor of the normalized inducing
representations at the restricted parameters is equivalent to the
pullback of the ambient normalized inducing representation. The
linear equivalence is multiplication on the tensor product of the
scalar lines. The same linear equivalence identifies the tensor of
the trivial compact representations with the trivial scalar
representation.

**Proof.** Multiplication sends a pure tensor of scalars to their
product and identifies the tensor product with $\mathbb C$. With
trivial Cartan coefficients, this map and its inverse intertwine
the Cartan actions. The product normalization lemma lifts both maps
to the normalized inducing actions and preserves their underlying
linear maps. For the compact actions, every factor acts trivially,
so multiplication intertwines these actions as well. $\square$

For a family of representations $V_i$ of groups $G_i$, the external
tensor action of $\prod_i G_i$ is given on pure tensors by
$$
 (g_i)_i\cdot \bigotimes_i v_i = \bigotimes_i (g_i\cdot v_i).
$$
For a chosen index $j$, the natural identification of the indexed
tensor with $(\bigotimes_{i\ne j}V_i)\otimes_{\mathbb C}V_j$
intertwines the product actions. This follows from the same formula
on pure tensors, which span the source.

**Proposition.** Let the finite family of Borel Lie algebras
$\mathfrak b_i$ have injective maps into $\mathfrak b$ with independent
ranges spanning $\mathfrak b$. Assume that the images of distinct
factors commute. Let $D_i$ and $D$ denote the differentials of the
factor and original split logarithms, with $D_i$ surjective onto its
Cartan. If the identity for the sum of the factor logarithm
differentials and the adjoint trace identities hold, the original
positive-root sum restricts to the respective sum on every factor.
In the normalized inducing representations, a split finite Cartan
inclusion and its retraction therefore remain intertwiners under the
Cartan projection and logarithm identities.

**Proof.** The sum of the factor maps is an isomorphism and preserves
the coordinatewise bracket by commutation. On the product Lie
algebra, each adjoint operator is the sum of its separate coordinate
operators. Cyclicity of trace for the inclusion and projection of
each coordinate gives the sum of the factor traces. Evaluate the
formula on a vector supported in one factor and use surjectivity
of $D_i$ to identify the root-sum restriction. On an inducing
tuple, the original exponential is the product of the factor
exponentials. Multilinearity combines these exponentials into
one scalar on the indexed tensor. Both intertwiners thus retain
their underlying linear maps, including the retraction identity.
$\square$

For multiplication of commuting smooth factor homomorphisms, it
suffices to compare the Cartan projections and the split logarithms
on each factor. Multiplicativity of the projections and additivity
of the logarithms give the identities on every inducing tuple.
Differentiating the factor identities and summing over the factors
gives the required identity for the logarithm differentials.

When the multiplication homomorphism is a local diffeomorphism,
its differential composed with the inverse of the coordinate
projection differentials is the required Lie algebra isomorphism.
The chain rule along the coordinate inclusions, whose differentials
sum to the identity after projection to the factors, gives the
logarithm differential identity for this isomorphism.

**Proposition (the pointwise tensor of induced functions).** Let $i$ range over a finite set.
For each $i$ let $B_i\to G_i$ be a group homomorphism and $\sigma_i$ a complex representation on
$V_i$. Denote by $F_i$ the functions satisfying $f_i(bg)=\sigma_i(b)f_i(g)$, where $b$ acts on
$G_i$ through the specified homomorphism. There is an injective linear map into the
corresponding space on $\prod_i G_i$, given by
$$
J\!\left(\bigotimes_i f_i\right)((x_i)_i)=\bigotimes_i f_i(x_i).
$$
It intertwines right translations. For real Lie groups with smooth product projections and
inclusions and finite-dimensional coefficients, it restricts to the smooth compact-finite spaces
and intertwines the complexified infinitesimal actions. A linear equivalence of the
finite-dimensional tensor coefficient space transports these assertions to the new coefficients.

**Proof.** Multilinearity defines $J$ and covariance holds coordinatewise. The evaluations on
$F_i$ separate vectors. They continue to do so after tensoring by an identity map, by expansion
in a basis of the other factor. Applying this fact successively proves injectivity. The
displayed identity gives translation equivariance. In finite-dimensional coefficient spaces the
multilinear tensor map is smooth. A pure tensor of functions in finite-dimensional
compact-invariant spaces lies in the image of their tensor product, itself finite-dimensional
and invariant. These facts give smoothness and compact finiteness on the entire source.

For a real tangent vector $X$ in the product let $X_i$ be its image under the differential of
the $i$th projection and let $D_X$ denote differentiated right translation. The multilinear
product rule gives
$$
D_XJ(\otimes_i f_i)(x)=
\sum_j f_1(x_1)\otimes\cdots\otimes D_{X_j}f_j(x_j)\otimes\cdots\otimes f_n(x_n),
$$
after ordering the factors. The assertion is independent of the order. Complex linearity gives
the complexified action. $\square$

**Corollary (distinguished product constituents).** Let $Q_i$ be distinguished simple
subquotients of smooth compact-finite induced modules, containing their specified compact types
$U_i$ with multiplicity one. Then the induced module of the product contains a simple
subquotient isomorphic to $\bigotimes_i Q_i$ with compact type $\bigotimes_i U_i$.

**Proof.** The complexified product tangent algebra maps onto the product of the complexified
factor algebras because scalar extension commutes with finite direct sums. Apply the
simple-subquotient corollary with the injection $J$. More generally, any equivariant injection
carries a given simple subquotient to the quotient of the image of its numerator by the image of
its denominator. It preserves the specified compact-type occurrence. $\square$

**Proposition.** Let $H$ have finite index in $K$. Suppose that the
joint actions of $K$ and a complex Lie algebra on $V$ are compatible.
Let $Q$ be a simple subquotient of $V$ for these actions. Let $U$ be
an $H$-type occurring in the restriction of $Q$ to $H$, and suppose
that $V$ restricted to $H$ has a distinguished simple subquotient
for $U$. Then every simple subquotient of the restricted $V$
containing $U$ admits an injective joint intertwiner into $Q$
restricted to $H$.

**Proof.** The restriction of $Q$ is a finite direct sum of simple
joint modules. A nonzero compact intertwiner from $U$ to $Q$
has nonzero projection to some simple summand. That summand is a
subquotient of the restricted $V$, since its quotient map is the
quotient map onto $Q$ followed by the projection to the summand.
Uniqueness of the distinguished subquotient supplies a joint
isomorphism from the given simple subquotient to this summand.
Compose with the inclusion of the summand into $Q$. $\square$

**Proposition.** Let $p:K'\to H$ and $t:\mathfrak h'\to\mathfrak h$ be
surjective homomorphisms of groups and complex Lie algebras,
respectively. Suppose a joint module $V'$ for $K'$ and $\mathfrak h'$
is isomorphic to the pullback of a joint module $V$ for $H$ and
$\mathfrak h$. Let $U$ be a representation of $H$. Every simple
subquotient of $V'$ containing the pullback of $U$ is the pullback of
a simple subquotient of $V$ containing $U$, up to joint isomorphism.

**Proof.** The ambient isomorphism conjugates the algebras generated
by the respective actions. Surjectivity of $p$ and $t$ shows that
the algebra downstairs is unchanged by pullback. Transport the
numerator of the given subquotient by the inverse ambient
isomorphism, and transport its denominator by the resulting
isomorphism of numerators. The induced quotient isomorphism is
semilinear for the isomorphism of generated algebras, and complex
linear because this algebra isomorphism fixes scalars. It
intertwines the stated actions on the quotient. Simplicity is
preserved by the algebra isomorphism. A nonzero intertwiner from
the pullback of $U$ then intertwines the actions of $H$ by
surjectivity of $p$. $\square$

Suppose furthermore that $V$ is the finite-index restriction of an
ambient joint module and $Q$ is an original simple constituent in
which $U$ occurs upon restriction. If $U$ specifies a unique simple
subquotient of $V$, then the simple subquotient of $V'$ embeds into
the pullback of the restriction of $Q$. Indeed, compose the inverse
of the descended quotient isomorphism with the pullback of the
finite-index embedding just proved.


**Lemma.** Let $p:K'\to K$ and $q:M'\to M$ commute with the
finite Cartan inclusions $i:M\to K$ and $i':M'\to K'$. Let
$\kappa$ be a smooth compact representation of $K$ and let $\mu$
be a smooth compact representation of $K'$ with irreducible
restriction to $M'$. Suppose $K'$ is generated by smooth periodic
rotations of period $4\pi$ with half-turns in $i'(M')$, and
both $\kappa\circ p$ and $\mu$ have level at most $1/2$ on these
rotations. A Cartan embedding
$a:\mu\circ i'\hookrightarrow\kappa\circ i\circ q$ then
intertwines the actions of $K'$. The two compact coinduction orbit
maps $F(v)(k)=\kappa(k)v$ and $F'(u)(k')=\mu(k')u$ satisfy
$F(a u)(p k')=a(F'(u)(k'))$. The type $\mu$ has multiplicity
one in the smooth compact coinduction from $\mu\circ i'$.

**Proof.** The Cartan intertwining equation applies to every
half-turn, so the endpoint criterion extends $a$ to $K'$.
The identity of orbit functions is the resulting intertwining
equation. Evaluation at the identity sends the compact orbit map
back to the identity on its Cartan restriction. Frobenius
reciprocity and Schur's lemma give multiplicity one. $\square$

If the original compact type is irreducible and occurs with
multiplicity one, its prescribed inclusion lifts to the numerator
of every subquotient containing the type. In fact, lift the
occurrence in the quotient by compact exactness. Its composition
with the inclusion of the numerator is a nonzero scalar multiple
of the prescribed inclusion. Rescaling gives the prescribed
lift. The resulting map to the quotient is nonzero and hence
injective by irreducibility.
**Lemma.** Let $P'$ be a joint direct summand of $P$ with
inclusion $i$ and retraction $r$. Here a joint action consists
of an action of the compact group and an action of the complex
Lie algebra. Let $S\subseteq P$ be invariant under both actions
and let $s:S\to Q$ intertwine both actions, where $Q$ is jointly
simple. If a compact intertwiner $a:U\to S$ has image in
$i(P')$ and $s\circ a\ne 0$, then $Q$ is a simple subquotient
of $P'$ containing $U$.

**Proof.** The intersection $S\cap i(P')$ is invariant under both
actions, and $r$ embeds it in $P'$. Its image under $s$ is
nonzero since it contains the image of $s\circ a$. Simplicity
makes that image all of $Q$. The resulting quotient retains
the compact occurrence given by $s\circ a$. $\square$


**Proposition.** Let $Q=S/N$ be a jointly simple subquotient
of a module $V$ with compact group $K$ and complex Lie algebra
$\mathfrak g$. Let $H\subseteq K$ have finite index and
assume the usual covariance of the Lie action under $K$.
Pull the restricted actions back along surjective homomorphisms
$K'\to H$ and $\mathfrak g'\to\mathfrak g$. Let $V'$ be a
joint direct summand of the resulting pullback of $V$. Suppose that
a compact intertwiner $a:U\to S$ for $K'$ has image in $V'$
after inclusion in $V$, and that the composite $U\to Q$ is
nonzero. If $U$ specifies a unique simple subquotient of $V'$
up to joint isomorphism, that subquotient embeds in the pullback of
the restriction of $Q$.

**Proof.** Finite-index restriction expresses $Q$ as a finite
direct sum of simple joint modules. The compact occurrence has
nonzero projection on some summand $Q_1$. The pullback of $Q_1$
remains simple because both acting homomorphisms are surjective.
The preceding intersection lemma applied to $S\cap V'$ and the
composite $S\to Q\to Q_1$ identifies $Q_1$ as a simple
subquotient of $V'$ containing $U$. Uniqueness in $V'$ then
gives the claimed embedding through the inclusion of $Q_1$ in
$Q$. $\square$

**Proposition.** Suppose that two modules with actions of compact
groups and complexified real Lie algebras are intertwined by a
complex-linear isomorphism. Suppose the compact groups are compared
by an isomorphism and the complex Lie algebras by the complexification
of a real Lie algebra isomorphism. For a compact type and its pullback
by the compact group isomorphism, the corresponding distinguished
constituent unitarizability conditions are equivalent.

**Proof.** Apply descent of simple subquotients along the two
isomorphisms to a subquotient that contains the prescribed compact
type. The resulting quotient contains the corresponding type,
and the quotient intertwiner transfers the positive definite
Hermitian form. The intertwining identities and surjectivity of the
compact and real Lie isomorphisms give invariance under both target
actions. The inverse isomorphisms give the converse. $\square$


**Proposition.** Let $K_1$ and $K_2$ have smooth families of
rotations generating each factor, and let each factor carry a smooth
finite-dimensional representation with rotation level at most $c$.
On $K_1\times K_2$, take the rotations in either factor with identity
in the other. These rotations generate the product. The external
tensor representation is smooth and has level at most $c$ on them.

**Proof.** The subgroup generated by the product rotations contains
the images of the generating families in both factors. It contains
both factors and hence their product. Smoothness follows from
pullback along the projections and smoothness of the tensor action.
For a rotation in the first factor, use a basis of the second
representation space. Each coordinate map into the first
representation intertwines the motion of the curve and therefore
the imaginary differential. An eigenvector of the product action
has a nonzero coordinate, which is an eigenvector on the first
space with the same eigenvalue. The same argument with the factors
exchanged proves the other bound. $\square$

**Lemma.** For a finite family of compact groups $K_i$, suppose a
family of rotations generates each $K_i$. The rotations acting in
one factor and trivially in the other factors generate $\prod_i K_i$.

**Proof.** The generated subgroup contains the image of every $K_i$,
since it contains the image of each generating rotation. Every tuple
is the product of its single-factor entries. $\square$

**Corollary.** Assume that the factor types and the ambient type
have level at most $1/2$, the factor rotations have period $4\pi$,
and the product compact map takes each such rotation to the
corresponding ambient rotation up to orientation. Suppose that the
half-turns lie in the factor Cartan groups. For an irreducible
product Cartan type, an inclusion into the ambient Cartan action
which commutes with the prescribed maps extends to the product
compact group. It identifies the orbit inclusions and yields
multiplicity one in the selected summand.

**Proof.** The product spectrum and the restriction comparison
with signs give the level bounds for both compact representations
on the generating family. The Cartan comparison intertwines the
half-turns. Apply the compact occurrence proposition. $\square$

**Lemma.** In the injective compact realization of the full
pullback as equivariant functions, suppose the original compact
occurrence evaluates to the identity, and the product occurrence
after inclusion into the full pullback evaluates to the Cartan
inclusion. A lift of the original occurrence to its numerator,
composed with the product compact type inclusion, maps into the
selected summand. If its original image in the quotient and the
product compact type inclusion are injective, the resulting map
into the original quotient is injective.

**Proof.** The image of the composed lift and the included product
occurrence have the same evaluation at the identity. Frobenius
reciprocity identifies the two compact intertwiners. Injectivity
into the quotient follows by composition. $\square$

For each prescribed factor series take a numerator and denominator of
its distinguished simple constituent. The inclusion and quotient maps
intertwine both actions, and the selected compact type has
multiplicity one in the quotient. The product theorem applied to these
quotients gives their external tensor as a simple subquotient of the
product series. An equivalence of the product compact type transports
its occurrence. The tensor unitarity criterion and uniqueness of the
distinguished factor subquotients give unitarizability precisely when
all the distinguished factor constituents are unitarizable.

**Proposition.** Let $G,G_1,G_2$ be monoids, let $p_i:G\to G_i$
be homomorphisms, and let $f_i:V_i\to W_i$ be intertwiners of
representations of $G_i$ over a field $k$, for $i=1,2$. Then
$f_1\otimes f_2$ intertwines the tensor product actions of $G$
obtained by restriction along $p_1,p_2$. If both $f_i$ are
injective, so is their tensor product.

**Proof.** Equivariance follows by evaluation on pure tensors.
Every vector space over $k$ is flat, so tensoring either injective
map with the identity preserves injectivity. The tensor product
of the two maps is the composite of those two injections. $\square$

**Corollary.** If $V_1$ is irreducible and $G_1$ acts trivially
on it, the tensor product action of $G$ on $V_1\otimes_k V_2$
is equivalent to the action on $V_2$ via $p_2$.

**Proof.** A nonzero vector in $V_1$ spans an invariant line.
Irreducibility implies that this line is all of $V_1$. The
result follows by identifying $V_1$ with $k$ and applying
the canonical scalar tensor equivalence. $\square$
