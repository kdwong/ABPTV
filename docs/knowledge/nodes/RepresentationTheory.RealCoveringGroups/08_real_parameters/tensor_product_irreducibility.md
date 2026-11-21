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
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CoinducedProductSmooth
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CoinducedProductDifferential
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.CoinducedProductDistinguished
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
    - Langlands.RealCoveringGroups.coinducedProductIntertwiner_mem_smoothFinite
    - Langlands.RealCoveringGroups.exists_smoothFiniteCoinduced_product_intertwiner
    - Langlands.RealCoveringGroups.rightTranslationDerivative_pointwiseTensor
    - Langlands.RealCoveringGroups.exists_differentiatedCoinduced_product_intertwiner
    - Langlands.RealCoveringGroups.isSimpleJointTypeSubquotient_coinducedProduct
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

**Proposition.** Let $G,H$ be groups and let $U,V$ be
finite-dimensional irreducible complex representations of $G,H$,
respectively. Then $U\otimes_{\mathbb C}V$ is irreducible under the
external tensor action of $G\times H$.

**Proof.** Every subspace invariant under $G\times H$ is invariant
under the two group algebras, acting in their respective factors.
By Schur's lemma the endomorphisms of $U$ over $\mathbb C[G]$ are
scalar. The irreducibility criterion for the tensor of the two
algebra actions shows that the subspace is zero or the whole
tensor product. The tensor product is nonzero because both factors
are nonzero. $\square$

**Proposition.** Let $G$ and $H$ be groups, and let $V$ be a
finite-dimensional irreducible complex representation of $G\times H$.
For every irreducible subrepresentation $U$ of $V|_G$, there is
an irreducible complex representation $W$ of $H$ such that
$V\simeq U\otimes W$ for the external tensor action. At least
one such $U$ exists.

**Proof.** Choose $U$ as stated. For existence one can take a
nonzero $G$-invariant subspace of least dimension. The action of
$H$ on $V$ commutes with $G$ and therefore acts on
$W=\operatorname{Hom}_G(U,V)$ by postcomposition. Evaluation
$U\otimes W\to V$ is a nonzero $G\times H$ intertwiner, so
it is surjective. Every nonzero $G$-homomorphism from $U$ to $V$
has simple image isomorphic to $U$. Consequently $V|_G$ is
the sum of those simple images. It is semisimple, and every
simple summand is isomorphic to $U$. Schur's lemma then identifies
evaluation with the isomorphism from the tensor of $U$ and its
multiplicity space onto the full isotypic representation.
If $W$ had a nonzero proper $H$-invariant subspace, its tensor
with $U$ would give a nonzero proper $G\times H$-invariant
subspace of $V$. Thus $W$ is irreducible. $\square$

**Corollary.** If $G,H$ are Lie groups and $V$ is smooth for the
product Lie group structure, both tensor factors may be taken
smooth.

**Proof.** Tensoring with a fixed nonzero vector of $W$ gives
an injective intertwiner $U\to V|_G$. Tensoring with a fixed
nonzero vector of $U$ gives an injective intertwiner $W\to V|_H$.
In each case the injective linear map admits a linear left
inverse, which expresses the factor orbit maps through the
smooth restricted orbit maps. $\square$

**Proposition.** An irreducible finite-dimensional representation
of a finite product of finite groups is the external tensor product
of irreducible representations of the factors.

**Proof.** The empty product has the scalar irreducible
representation, which is also the empty tensor. For a nonempty
index set, choose one factor and an irreducible constituent of its
restriction. Finite-group semisimplicity supplies that constituent.
The two-factor tensor decomposition identifies the original
representation with the tensor of this constituent and an
irreducible representation of the complementary product.
Induction on the number of factors decomposes the latter.
The indexed tensor equivalence for separating a factor assembles
the corresponding equivariant isomorphism. $\square$

**Corollary.** Let $q\colon\prod_i M_i\to M$ be a group homomorphism
from a finite product of finite groups. Let $\delta$ be a
finite-dimensional representation of $M$. An irreducible constituent
of the restriction of $\delta\circ q$ to a prescribed factor extends
to a split irreducible tensor summand of $\delta\circ q$. Each tensor
factor embeds in the corresponding restriction of $\delta\circ q$.

**Proof.** Apply the two-factor split inclusion theorem with the
prescribed factor first and the complementary product second.
Decompose the complementary constituent by the preceding
proposition. Transport the inclusion and retraction along the
indexed tensor equivalence. For any one coordinate, tensor with
fixed nonzero vectors in the other factors. This gives an injective
map intertwining the chosen factor. Composing with the summand
inclusion proves the stated occurrence. $\square$

If no factor is prescribed, choose an irreducible subrepresentation
of the nonzero Cartan pullback by semisimplicity. Maschke's theorem
gives a retraction of the inclusion. Decomposing this subrepresentation
and transporting the two maps gives a split tensor summand.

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

**Proposition.** Let $M_1$ and $M_2$ be finite groups and
$q:M_1\times M_2\to M$ a group homomorphism. Let $\delta$ be a
finite-dimensional complex representation of $M$. If $\delta_1$
is an irreducible constituent of $\delta\circ q$ restricted to the
first factor, there is an irreducible constituent $\delta_2$ of
its restriction to the second factor such that
$\delta_1\otimes_{\mathbb C}\delta_2$ is an irreducible direct summand of
$\delta\circ q$. The inclusion of the summand has an equivariant
retraction.

**Proof.** First suppose the product representation is irreducible.
Let $N$ be the kernel of the projection to $M_2$. The first
projection identifies $N$ with $M_1$. The first-factor type extends
to the product by the first projection. The normalizer multiplicity
theorem makes the original representation the tensor product of
this extending type and an irreducible representation of
$(M_1\times M_2)/N\cong M_2$.

For the general case, decompose the product representation by
Maschke's theorem. Some projection of the first-factor
intertwiner to an irreducible summand is nonzero and hence
injective. Use the irreducible case on this summand. Tensoring a
vector of the second factor with any fixed nonzero first-factor
vector, then composing with the summand inclusion, embeds the
second type in its original restriction. The projection to the
chosen summand gives the asserted retraction. $\square$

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

**Proposition.** Let \(A,B\) be unital complex algebras and let \(V,W\)
be simple left modules over \(A,B\), respectively. Suppose
\(\operatorname{End}_A(V)=\mathbb C\,\mathrm{id}_V\). Every complex
subspace of \(V\otimes_{\mathbb C}W\) invariant under all the operators
\(a\otimes 1\) and \(1\otimes b\), for \(a\in A\) and \(b\in B\),
is either zero or the whole tensor product.

**Proof.** Let \(S\) be a nonzero invariant subspace and choose
\(0\ne x\in S\). With respect to a basis of \(V\) one may write
\(x=\sum_{i\in I}v_i\otimes w_i\), where \(I\) is finite and the
\(v_i\) are distinct basis vectors. Choose \(j\in I\) with \(w_j\ne 0\).
The projection onto \(\mathbb C v_j\) along the other basis vectors
commutes with \(\operatorname{End}_A(V)\). By the Jacobson density
theorem, an element \(a\in A\) agrees with this projection on each
\(v_i\) for \(i\in I\). Thus \(v_j\otimes w_j=(a\otimes 1)x\) belongs to
\(S\). Since \(v_j\) and \(w_j\) generate \(V\) and \(W\) over their
respective algebras, \(S\) contains every pure tensor and hence the
whole tensor product. \(\square\)

**Corollary.** For two complex representations with compact and
complex Lie-algebra actions, assume simplicity for their respective
[[node:unitary_shimura.joint_action_algebra|joint action algebras]].
If the first representation contains a compact type with multiplicity
one, the external tensor product has only the zero and full invariant
subspaces for the product actions.

**Proof.** Restrict the compact and Lie-algebra actions of the product
to each factor. This gives the generators of the corresponding joint
action algebra acting on that factor. An invariant complex subspace
is stable under all sums, products, and complex scalar multiples of
these generators. It is therefore stable under \(a\otimes1\) and
\(1\otimes b\) for the two joint action algebras. Apply the lemma on
scalar endomorphisms and the proposition. \(\square\)

**Proposition.** For each of two groups with specified complex Lie-algebra
actions, let $V_i$ be a joint module, $S_i\subseteq V_i$ an invariant
subspace, and $S_i\twoheadrightarrow Q_i$ a simple quotient for the two
actions, where $i\in\{1,2\}$. Suppose that for each $i$ a compact type
$U_i$ occurs in $Q_i$, and that $U_1$ occurs in $Q_1$ with multiplicity
one. Then $Q_1\otimes_{\mathbb C}Q_2$ is isomorphic for both product
actions to a simple subquotient of $V_1\otimes_{\mathbb C}V_2$ containing
$U_1\otimes_{\mathbb C}U_2$.

**Proof.** Exactness of tensor product over $\mathbb C$ gives an
inclusion $S_1\otimes S_2\hookrightarrow V_1\otimes V_2$ and a
surjection $S_1\otimes S_2\twoheadrightarrow Q_1\otimes Q_2$. Both
maps intertwine the compact and Lie-algebra actions, as one sees by
applying each action to pure tensors. The preceding corollary gives
simplicity of the quotient. If $f_i\colon U_i\to Q_i$ are nonzero
compact intertwiners, then $f_1\otimes f_2$ is a compact intertwiner
whose value at $u_1\otimes u_2$ is nonzero whenever both $f_i(u_i)$
are nonzero. Thus the quotient contains the indicated type. $\square$

The same conclusion holds in any joint module into which the tensor
product of the two ambient modules embeds, with compact group the
product of the two compact groups. The complex Lie algebra may act
through a surjection onto the product of the factor Lie algebras.
Compose the inclusion of the tensor of the numerators with the given
embedding. Surjectivity of the Lie algebra homomorphism preserves
simplicity of the tensor of the quotients, since the same operators
act on that tensor.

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

**Lemma.** For $i=1,2$, let $B_i\to G_i$ be a group homomorphism
and let $V_i$ be a complex representation of $B_i$. The map on pure
tensors of equivariant functions defined by
$(f_1\otimes f_2)(g_1,g_2)=f_1(g_1)\otimes f_2(g_2)$ extends to a
linear map to the equivariant functions on $G_1\times G_2$ for the
external product inducing action. This map intertwines the right
translation action of $G_1\times G_2$.

**Proof.** The covariance condition on the product holds componentwise.
The formula is bilinear and therefore extends to the tensor product.
Right translation commutes with the formula on pure tensors and hence
on their linear span. $\square$

The map is injective. Indeed, tensoring the evaluations on either
function space by the identity on a complex vector space still gives a
family with common kernel zero. To see this, expand a tensor in a basis
of the unchanged factor. Each coefficient belongs to the common kernel
of the original evaluations, hence every coefficient vanishes. Apply
this first with the second evaluation fixed and then with the first
factor unchanged.

If each function lies in a finite-dimensional invariant subspace for
the corresponding compact subgroup, its tensor lies in the image of
the tensor product of these two invariant subspaces. That image is
finite dimensional and invariant for the product compact subgroup.
If the functions are smooth and their coefficient spaces finite
dimensional, the pointwise tensor is smooth. The tensor map on
coefficient vectors is continuous bilinear and hence smooth, and the
two functions pulled back by the product projections are smooth.

**Proposition.** For a finite family of equivariant function spaces
on groups $G_i$, the pointwise tensor map into the equivariant
functions on $\prod_i G_i$ is injective and intertwines right
translation. Its value on a pure tensor of functions at $x=(x_i)_i$
is $\bigotimes_i f_i(x_i)$.

**Proof.** The tensor of the evaluations is multilinear in the
functions. Equivariance and right-translation compatibility hold
on pure tensors coordinate by coordinate. To prove injectivity,
separate a chosen factor and write the indexed tensor as a binary
tensor. For any fixed evaluation on the complementary product,
the evaluations on the chosen factor separate vectors after
tensoring with the identity. Induction on the number of factors
gives separation on the complementary product as well.
$\square$

**Corollary.** Suppose the product is a real Lie group with smooth
coordinate projections. Assume the factor coefficient spaces are
finite dimensional and realize their tensor product as a normed
space by a linear equivalence. The pointwise tensor map, followed
by this equivalence on coefficients, embeds the tensor of the
smooth compact-finite induced spaces into the smooth compact-finite
induced space of the product. It intertwines the product compact
action, and on pure tensors its values are the transported tensors
of the factor values.

**Proof.** A basis in each coefficient space writes the tensor
map into the normed realization as a finite sum of products of
continuous coordinate functionals multiplied by fixed vectors.
It is therefore continuous multilinear and smooth. Composing
with the smooth projections and the factor functions proves
smoothness of each pointwise pure tensor. For compact finiteness,
take finite-dimensional invariant spaces containing the factor
functions and use the image of their tensor product. Both
properties extend linearly to the tensor product.
$\square$

**Proposition.** Suppose the inclusions of the factors are also smooth.
Write $D_X$ for the derivative at the identity of $y\mapsto F(xy)$
in direction $X$, evaluated as a function of $x$. For
$F(x)=a(\bigotimes_i f_i(x_i))$, where $a$ is the linear equivalence
on coefficients, $D_XF(x)$ is the sum of the tensors obtained by
replacing $f_i(x_i)$ by $D_{dp_i(X)}f_i(x_i)$ in the $i$-th
argument and applying $a$. Here $p_i$ is the $i$-th coordinate
projection of the product group.

**Proof.** If $X$ lies in the image of the differential of one factor
inclusion, the translated function along that factor varies in just
one tensor argument. The chain rule for the continuous linear map
in that argument gives the corresponding term. Differentiating the
product of the separate coordinate inclusions expresses every $X$
as the sum of the images of its projected tangent vectors.
Linearity of the derivative yields the assertion. $\square$

For the complexified action, apply each factor action to the
complexified differential of the corresponding projection. On
the tensor of the factor function spaces, sum the resulting
operators acting in their respective arguments. On a pure tensor,
the pointwise map carries each argument update to the same
update in the coefficient tensor. The derivative formula proves
the intertwining equality on pure tensors of functions and pure
tensors of scalar and real tangent vector. Complex linearity
extends the equality in both arguments. The same pointwise map
therefore intertwines the compact and complex infinitesimal actions.

**Proposition.** Let $V_i$ be simple modules for complex algebras
$A_i$, indexed by a finite set, with scalar endomorphism algebras.
Every subspace of $\bigotimes_i V_i$ invariant under the separate
$A_i$-actions is zero or the whole tensor product.

**Proof.** The product of the chosen bases of the $V_i$ indexes
a basis of pure tensors. A nonzero vector in the invariant subspace
has finite support in this basis. Fix one tuple in the support.
For each $i$, the projection onto its chosen basis vector is
linear over $\operatorname{End}_{A_i}(V_i)$ because this algebra
acts by scalars. By Jacobson density, some element of $A_i$ agrees
with this projection on the finitely many basis vectors in that
coordinate of the support. Acting successively by these elements
leaves just the chosen pure tensor with its nonzero coefficient.
Each factor basis vector in this tensor generates its simple
module, so the invariant subspace contains every pure basis tensor.
$\square$

For the compact and Lie algebra actions, an invariant subspace
is invariant under each compact factor acting in its own coordinate.
Surjectivity of the tuple of infinitesimal projections also permits
every direction supported in one coordinate. Invariance therefore
extends to the algebra generated by these operators for each
factor. A nonzero compact type of multiplicity one gives the
scalar endomorphism condition in each simple factor, so the
preceding proposition applies.

**Corollary.** Suppose the finite tensor of the ambient modules
embeds into another joint module by a map intertwining the compact
and infinitesimal actions. Assume each factor has a simple
subquotient with a compact type of multiplicity one, and the
infinitesimal projections are jointly surjective. Then the tensor
of the factor subquotients occurs as a simple subquotient of the
target and contains the tensor of the specified compact types.

**Proof.** Tensor the inclusions of the factor numerators and the
quotient maps. Over the field, the resulting maps are injective and
surjective, respectively. They intertwine the separate actions on
pure tensors and therefore on the whole tensor. Injectivity into
the target proves preservation of brackets for the sum action on
the numerator, and surjectivity proves it on the quotient. The
preceding irreducibility theorem gives simplicity. The tensor of
the compact-type maps is nonzero because a pure tensor of nonzero
factor vectors is nonzero. $\square$

Apply the corollary to the finite-product pointwise tensor map of
smooth compact-finite principal series. The actual complexified
tangent projections supply the surjectivity hypothesis. The tensor
of the simple factor constituents thus occurs in the principal
series on the product, with its tensor compact type and with the
ordinary differentiated right translation inducing its Lie action.

Consequently the injective map on equivariant functions restricts to
an injective intertwiner from the tensor product of the smooth
compact-finite spaces into the smooth compact-finite space on the
product. Indeed the tensor product of the inclusions is injective over
$\mathbb C$, and pure tensors span its source.

On a pure tensor the infinitesimal right translation by $(X_1,X_2)$
is the sum of the tensors obtained by differentiating in the first
factor and in the second factor. Indeed the total differential on
the product is the sum of its partial differentials. In either
partial differential the other coefficient is fixed, so the chain
rule for tensoring with that fixed vector gives the stated formula.
By complex linearity this gives equivariance for the complexified
Lie algebra actions. The product of the complexified factor actions
is evaluated at the scalar extensions of the two tangent projections.

**Lemma.** An injective map of joint modules carries a simple
subquotient containing a prescribed compact type to a simple
subquotient of the target containing the same type.

**Proof.** Compose the numerator inclusion with the injective
map. Its image is an invariant subspace isomorphic to the
original numerator. The given quotient of the numerator
therefore induces the same simple quotient of the image.
The compact-type map transfers along this isomorphism. $\square$

**Proposition.** Let $J_i$ be the distinguished constituent of the
smooth compact-finite coinduced module on $G_i$, with distinguished
compact type $U_i$, for $i=1,2$. The external tensor product
$J_1\otimes_{\mathbb C} J_2$ is isomorphic to a simple subquotient of
the corresponding coinduced module on $G_1\times G_2$. The subquotient
contains the compact type $U_1\otimes_{\mathbb C}U_2$.

**Proof.** Choose numerator submodules and quotient maps representing
the two constituents. Tensor their inclusions and compose with the
injective pointwise tensor map into the smooth compact-finite module
on the product. Tensor the two quotient maps to obtain a surjection
from the tensor of the numerators. The differential identity above
ensures that both maps intertwine the compact and infinitesimal
actions. The complexified product tangent Lie algebra maps
surjectively onto the product of the two complexified factor Lie
algebras by the two projections, since scalar extension distributes
over finite products. Simplicity for the factor product actions
therefore gives simplicity for the induced product action. The
tensor product of the two nonzero compact type intertwiners is
nonzero. The image of the tensor of the numerators, divided by the
corresponding quotient kernel, is the required subquotient. $\square$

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
