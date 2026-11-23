---
id: unitary_shimura.imaginary_parameter_group_centralizer
title: The Group Centralizer of the Imaginary Parameter
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.imaginary_parameter_centralizer
- unitary_shimura.lie_group_exponential
- unitary_shimura.long_root_compact_adjoint
- affine_group_schemes.real_points_linear_representation
- root_data.split_cartan_lie_basis
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ImaginaryParameterGroupCentralizer
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ImaginaryParameterWeylSeparation
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalImaginaryWeylStabilizer
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalImaginaryWeylGeneration
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalImaginaryDominance
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviRankOneRestriction
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviRotationEndpoint
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviNormalizedRootData
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviRootFamily
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviGroupInvolution
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviCartanLogarithm
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviCoverIntersections
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviInducingData
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviDistinguishedComparison
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactWeylRepresentatives
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringExponentialProduct
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ReductiveCoveringExponentialProduct
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ExponentialSubgroupDifferentialImage
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringExponentialFactors
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.ReductiveLeviCoveringProduct
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviPositiveFactorImage
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviCompactFactorImage
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviBorelKernelDifferential
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviFactorSubgroupImages
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviFactorLiftGeometry
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviSplitFactorComponent
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductFactorTransport
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductOfFactorLifts
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviConnectedProductCover
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviFactorInducingData
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductBorelFactors
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.LinearLeviBorelProduct
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalConnectedFactorCenter
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductLieStructure
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductTangent
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductLieProjections
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductKernel
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviSplitCenterProductSubgroups
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCoveringSubgroupDifferential
  declarations:
  - Langlands.RealCoveringGroups.lieGroupExp_add_of_lie_eq_zero_of_cover
  - Langlands.RealCoveringGroups.exists_exponentialSubgroup_product_eq_identityComponent_of_cover
  - Langlands.RealCoveringGroups.exists_center_derived_exponentialSubgroup_product_eq_identityComponent_of_cover
  - Langlands.RealCoveringGroups.exponentialSubgroup_top_eq_connectedComponentOfOne
  - Langlands.RealCoveringGroups.map_exponentialSubgroup_eq_of_differential
  - Langlands.RealCoveringGroups.map_connectedComponentOfOne_eq_exponentialSubgroup
  - Langlands.RealCoveringGroups.range_le_subgroup_of_differential_of_connected
  - Langlands.RealCoveringGroups.exponentialSubgroup_iSup_of_pairwise_lie_eq_zero
  - Langlands.RealCoveringGroups.exponentialSubgroup_derived_eq_iSup_simpleIdeals
  - Langlands.RealCoveringGroups.exists_factor_product_range_eq_connectedComponentOfOne
  - Langlands.RealCoveringGroups.isLocalDiffeomorph_noncommCoprod_of_bijective_differential_sum
  - Langlands.RealCoveringGroups.finite_central_ker_noncommPiCoprod
  - Langlands.RealCoveringGroups.comap_inducing_and_compact_eq_of_factorization
  - Langlands.RealCoveringGroups.ker_le_pi_of_finite_central_ker
  - Langlands.RealCoveringGroups.comap_inducing_inf_compact_eq_centralizer_inf
  - Langlands.RealCoveringGroups.map_pi_noncommPiCoprod_eq_iSup
  - Langlands.RealCoveringGroups.map_pi_exponentialSubgroups_eq_of_differential
  - Langlands.RealCoveringGroups.comap_inducing_and_compact_eq_of_connected_factorization
  - Langlands.RealCoveringGroups.comap_inducing_and_compact_eq_of_factor_product
  - Langlands.RealCoveringGroups.comap_inducing_and_compact_eq_of_identityComponent_factor_product
  - Langlands.RealCoveringGroups.factorBorel_images_of_positive_factor_product
  - Langlands.RealCoveringGroups.comap_inducing_and_compact_eq_of_splitCenter_factor_product
  - Langlands.RealCoveringGroups.connectedFactor_positive_factorization_of_original_retraction
  - Langlands.RealCoveringGroups.originalLinearLevi_product_preimages_of_factor_cartans
  - Langlands.RealCoveringGroups.exists_indexed_splitCenter_cover_of_binary
  - Langlands.RealCoveringGroups.map_splitCenter_factorProduct_eq_sup
  - Langlands.RealCoveringGroups.map_splitCenter_factorExponentialSubgroups_eq_of_differential
  - Langlands.RealCoveringGroups.bijective_homLieDifferential_of_subgroup_square
  - Langlands.RealCoveringGroups.finite_ker_of_factor_lift
  - Langlands.RealCoveringGroups.finite_center_of_surjective_finite_ker
  - Langlands.RealCoveringGroups.isLocalHomeomorph_factor_product_of_differential
  - Langlands.RealCoveringGroups.bijective_sum_of_independent_ranges
  - Langlands.RealCoveringGroups.exists_finiteCentralCover_connectedComponent_of_factor_product
  - Langlands.RealCoveringGroups.exists_levi_covering_product_with_inducing_and_compact_preimages
  - Langlands.RealCoveringGroups.exists_levi_covering_product_of_base_simpleIdeals
  - Langlands.RealCoveringGroups.map_connected_positiveInducing_le_of_simpleRootVectors
  - Langlands.RealCoveringGroups.range_comp_connected_positiveInducing_le_of_simpleRootVectors
  - Langlands.RealCoveringGroups.comp_cartanInvolution_eq_of_simpleRootVectors
  - Langlands.RealCoveringGroups.eqOn_identityComponent_of_homLieHom_eq
  - Langlands.RealCoveringGroups.comp_cartanInvolution_eqOn_identityComponent_of_simpleRootVectors
  - Langlands.RealCoveringGroups.map_compact_preimage_le_of_cartanInvolution
  - Langlands.RealCoveringGroups.inducingCartanKernel_inclusion_smooth_and_differential_range
  - Langlands.RealCoveringGroups.originalLeviFactor_subgroup_images_of_rankOne
  - Langlands.RealCoveringGroups.originalLeviFactor_subgroup_images_of_rankOne_on_identityComponent
  - Langlands.RealCoveringGroups.originalLeviConnectedFactor_subgroup_images_of_rankOne
  - Langlands.RealCoveringGroups.cartanSubalgebra_openSubgroup_and_exponential_image
  - Langlands.RealCoveringGroups.leviFactor_subgroup_images_of_lift
  - Langlands.RealCoveringGroups.leviFactor_cartan_comap_le_of_lift
  - Langlands.RealCoveringGroups.exists_leviFactor_lift_in_covering_preimage
  - Langlands.RealCoveringGroups.connectedComponent_doubleCoverPullback_projection
  - Langlands.RealCoveringGroups.exists_connected_leviFactor_lift
  - Langlands.RealCoveringGroups.exists_connected_positive_factor_of_covering
  - Langlands.RealCoveringGroups.leviFactor_cartan_geometry_of_covering
  - Langlands.RealCoveringGroups.exists_levi_covering_product_of_factor_squares
  - Langlands.RealCoveringGroups.exists_levi_covering_product_of_connected_pullbacks
  - Langlands.RealCoveringGroups.inducing_retraction_kernel_image_topology
  - Langlands.RealCoveringGroups.exists_leviFactor_inducing_retraction_of_covering
  - Langlands.RealCoveringGroups.exists_leviFactor_inducing_data_of_covering
  - Langlands.RealCoveringGroups.exists_levi_covering_product_of_borel_factorizations
  - Langlands.RealCoveringGroups.exists_linearLevi_product_of_borel_factorizations
  - Langlands.RealCoveringGroups.originalConnectedFactor_center_finite_and_le_compact
  - Langlands.RealCoveringGroups.exists_topologicalMulEquiv_connectedComponent_of_cover_section
  - Langlands.RealCoveringGroups.exists_topologicalMulEquiv_connectedComponent_of_connected_equiv
  - Langlands.RealCoveringGroups.factorProduct_smooth_coordinates_of_localHomeomorph
  - Langlands.RealCoveringGroups.contMDiff_pi_of_factorInclusions
  - Langlands.RealCoveringGroups.covering_product_subgroup_smooth_factor_maps
  - Langlands.RealCoveringGroups.sum_factorLieDifferential_eq_self
  - Langlands.RealCoveringGroups.surjective_realPiFactorProjections
  - Langlands.RealCoveringGroups.exists_realLinearEquiv_piFactorProjections
  - Langlands.RealCoveringGroups.surjective_complexifiedPiFactorProjections
  - Langlands.RealCoveringGroups.mem_centralizer_exp_line_iff
  - Langlands.RealCoveringGroups.subgroupTangentSet_centralizer_exp_line
  - Langlands.RealCoveringGroups.imaginaryParameterGroupCentralizer
  - Langlands.RealCoveringGroups.subgroupTangentSet_imaginaryParameterGroupCentralizer
  - Langlands.RealCoveringGroups.subgroupTangentSet_imaginaryParameterGroupCentralizer_realPoints
  - Langlands.RealCoveringGroups.mem_imaginaryParameterGroupCentralizer_of_neg_conj
  - Langlands.RealCoveringGroups.mem_imaginaryParameterGroupCentralizer_of_original_weylOrbit_negConj
  - Langlands.RealCoveringGroups.exists_compact_representative_of_split_weylGroup
  - Langlands.RealCoveringGroups.exists_weyl_representative_in_imaginaryParameterGroupCentralizer
  - Langlands.RealCoveringGroups.weylGroup_mem_closure_simple_coroot_zeros_of_fixed
  - Langlands.RealCoveringGroups.original_weyl_mem_closure_imaginaryLevi_simple_reflections
  - Langlands.RealCoveringGroups.jointCompactTypeSubquotientsEquivalent_negConj_of_imaginaryLevi_reflections
  - Langlands.RealCoveringGroups.exists_original_weyl_translate_imaginary_dominant
  - Langlands.RealCoveringGroups.sl2_image_mem_imaginaryParameterCentralizer
  - Langlands.RealCoveringGroups.exists_smooth_rankOneHom_into_imaginaryParameterLevi
  - Langlands.RealCoveringGroups.exists_smooth_normalizedRotation_into_imaginaryParameterLevi
  - Langlands.RealCoveringGroups.imaginaryLevi_rotation_endpoint_and_conjugation
  - Langlands.RealCoveringGroups.isNormalizedRootRotation_of_injective_inclusion_differential
  - Langlands.RealCoveringGroups.isNormalizedRootHom_of_normalizedRotation
  - Langlands.RealCoveringGroups.isNormalizedRootRotation_of_smooth_lift
  - Langlands.RealCoveringGroups.exists_normalized_root_datum_imaginaryParameterLevi
  - Langlands.RealCoveringGroups.exists_normalized_root_family_imaginaryParameterLevi
  - Langlands.RealCoveringGroups.exists_mulAut_imaginaryParameterGroupCentralizer
  - Langlands.RealCoveringGroups.le_imaginaryParameterGroupCentralizer_of_cartan
  - Langlands.RealCoveringGroups.levi_cartanSubgroups_eq_comap
  - Langlands.RealCoveringGroups.isSubgroupLieAlgebra_cartan_subgroupOf_levi
  - Langlands.RealCoveringGroups.mfderiv_restrictedBorelLog_eq_cartan
  - Langlands.RealCoveringGroups.preimageCover_preimage_subgroupOf
  - Langlands.RealCoveringGroups.exists_preimageCover_subgroupOf_mulEquiv
  - Langlands.RealCoveringGroups.genuine_and_inducing_irreducible_of_levi_restriction
  - Langlands.RealCoveringGroups.levi_restrictedCompactType_data
  - Langlands.RealCoveringGroups.levi_inducingData_compact_compatibility
  - Langlands.RealCoveringGroups.normalizedInducingRepresentation_restrict_via_finiteCartan
  - Langlands.RealCoveringGroups.exists_equiv_principalSeries_restrict_via_finiteCartan
  - Langlands.RealCoveringGroups.jointCompactTypeSubquotientsEquivalent_restrict_via_finiteCartan
verification:
  statement: accepted
  proof: accepted
  alignment: pending
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Proof of Proposition 8.1, pp. 724–726
---

# The Group Centralizer of the Imaginary Parameter

**Supplementary results.** The additional analytic assertions on this page are used in independent comparisons of parabolic induction. Their original proofs are identified in the [reference edition](https://github.com/kdwong/ABPTV/blob/c3863ce916cae85f3bc6f228628ff3afd87627e1/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/08_real_parameters/imaginary_parameter_group_centralizer.md).


**Definition.** For a finite-dimensional real Lie group $G$ with Lie algebra $\mathfrak g$ and
$Z\in\mathfrak g$, put $C_Z=Z_G(\{\exp(tZ):t\in\mathbb R\})$. For a semisimple $\mathfrak g$
with split Cartan subalgebra $\mathfrak a$ and a real-linear $\eta:\mathfrak a\to\mathbb C$,
let $H_\eta$ be the Killing-form dual of $\operatorname{Im}\eta$ on $\mathfrak a$. The
imaginary-parameter Levi is $L=C_{H_\eta}$. The Lie algebra centralizer is described in
[[node:unitary_shimura.imaginary_parameter_centralizer|the imaginary-parameter centralizer theorem]].

**Proposition (the centralizer).** We have $C_Z=\{g:\operatorname{Ad}(g)Z=Z\}$. If $G$ admits
a faithful smooth representation into the units of a real Banach algebra, the velocities at
the identity of curves in $C_Z$ form $\ker(\operatorname{ad}Z)$. This applies in particular to
the real points of a smooth affine real algebraic group.

**Proof.** Conjugation of $\exp(tZ)$ by $g$ gives $\exp(t\operatorname{Ad}(g)Z)$.
Differentiation at zero proves the first assertion. Differentiating
$\operatorname{Ad}(g(t))Z=Z$ along a curve in $C_Z$ gives $[g'(0),Z]=0$. Conversely, if
$[X,Z]=0$, then $\operatorname{Ad}(\exp(tX))Z=\exp(t\operatorname{ad}X)Z=Z$. A faithful
algebraic matrix representation induces a faithful smooth representation on real points.
$\square$

**Corollary (representatives).** If $g$ normalizes $\mathfrak a$ and
$\eta\circ\operatorname{Ad}(g)|_{\mathfrak a}=-\overline{\eta}$, then $g\in L$. In real-linear
coordinates $c:\mathfrak a\overset\sim\longrightarrow V$, let $w\cdot\nu=\nu\circ c\circ
w^\vee\circ c^{-1}$, where $w^\vee$ acts on $\mathfrak a$. If $\nu=w\cdot(-\overline\nu)$,
every representative of $w^\vee$ lies in $C_{H_{\nu\circ c}}$. If the root reflections have
representatives in $K$, one can choose a representative in $K\cap C_{H_{\nu\circ c}}$.

**Proof.** The imaginary part is invariant and the Killing form is invariant under
$\operatorname{Ad}(g)$, so $\operatorname{Ad}(g)H_\eta=H_\eta$. The parameter identity gives
the first assertion with $\eta=\nu\circ c$. A product of compact representatives represents
the product of their reflections. $\square$

**Lemma (dominance and stabilizer).** Let $\Delta$ be a base of a finite reduced
crystallographic root system with Weyl group $W$. Every real functional $f$ on the coroot
space has a dominant translate. If $f$ is dominant, its stabilizer is generated by the simple
reflections $s_\alpha$ with $f(\alpha^\vee)=0$.

**Proof.** Choose $w$ maximizing $\sum_{\beta>0}f((w\beta)^\vee)$. Right multiplication by
$s_\alpha$ negates the term indexed by $\alpha$ and permutes the others. Thus
$f((w\alpha)^\vee)\ge0$ for every simple $\alpha$. Now suppose $f$ is dominant. The indicated
reflections fix $f$ by the reflection formula. If $u\ne1$ fixes $f$, choose a simple $\alpha$
with $u\alpha<0$. Dominance and invariance give $0\le f(\alpha^\vee)=f((u\alpha)^\vee)\le0$.
Then $us_\alpha$ fixes $f$ and has smaller length. Induction proves the assertion. $\square$

**Proposition (restriction of rank-one data).** Let $j:J\hookrightarrow G$ be a Lie subgroup
with the subgroup topology, smooth inclusion and differential image
$\ker(\operatorname{ad}H_\eta)$. Let $\alpha$ have real coroot value under $\eta$, and let
$\phi:\mathfrak{sl}_2(\mathbb R)\to\mathfrak g$ carry the upper and lower matrix units $E,F$
into $\mathfrak g_\alpha,\mathfrak g_{-\alpha}$. Every smooth homomorphism
$\mathrm{SL}_2(\mathbb R)\to G$ with differential $\phi$ factors smoothly through $J$. For any
smooth homomorphism from a compact Lie group to $G$, a normalized rotation projecting to the
one-parameter subgroup with generator $\phi(E-F)$ takes values in the inverse image of $J$. If
that inverse image carries the prescribed immersed Lie subgroup structure, its restricted
rotation is smooth.

**Proof.** The coroot condition gives $\alpha(H_\eta)=0$. Hence $\phi(E),\phi(F)$ and their
bracket centralize $H_\eta$. They span the image of $\phi$. Naturality of the exponential
gives the factorization on an exponential neighborhood and hence on the connected group
$\mathrm{SL}_2(\mathbb R)$. In these charts the factorization is smooth, and translations give
smoothness throughout. The same exponential identity puts the projected rotation in $J$. The
restriction is continuous for the subgroup topology. Its composite with the smooth injective
immersion is the given smooth rotation, so the local immersion theorem gives smoothness of the
restriction. Projection gives the original generator. $\square$

**Corollary (the normalized Levi family).** Under the Cartan and involution identifications
for the Levi, every retained rank-one homomorphism and compact rotation projects to the
original one, with the prescribed infinitesimal generator, half-turn, and Cartan conjugation
signs.

**Proof.** Write $\phi=dj\circ\psi$. The derivative of the projected rotation is
$dj(\psi(E-F))$. Injectivity of $dj$ identifies its derivative in $J$. Thus $\psi(E-F)$ lies
in the image of the compact inclusion differential. The same differentiation applies after
transport by an injective smooth homomorphism, and injectivity gives the one-parameter law.
Membership of the half-turn in the restricted Borel and the conjugation identities follow by
inclusion, which is injective. The Cartan, root-space and involution identities for $\psi$
then give normalization. Apply the proposition at each root under the Levi root bijection.
$\square$

**Proposition (the inducing subgroups).** Suppose the Cartan involution $\vartheta$ acts by
$-1$ on $\mathfrak a$. Write $A=B\cap\vartheta(B)$, $K=G^\vartheta$, and $M=A\cap K$, where
$B$ is the original Borel. Assume that $A$ is abelian, its differential image is $\mathfrak
a$, and the subgroups carry the prescribed Lie structures and subgroup topologies. Then
$\vartheta$ restricts smoothly to $L$, $A\subseteq L$, and the Cartan, compact subgroup and
compact Cartan of $B\cap L$ are the inverse images in $L$ of $A,K,M$. For
$d=d(L\hookrightarrow G)_1$ injective, the Cartan inclusion in $L$ is injective on tangent
spaces with image $d^{-1}(\mathfrak a)$. If the ambient Borel logarithm restricts
differentially to $c$ on $\mathfrak a$, its differential on the Levi Cartan is $c\circ e$,
with $e$ the Cartan identification. The same logarithm formula holds for the projected Borel
inclusions of the double cover.

**Proof.** The involution takes $\exp(tH_\eta)$ to $\exp(-tH_\eta)$, so preserves its
centralizer. Its restriction is a continuous Lie group homomorphism, is its own inverse and
intertwines inclusion also after differentiation. The one-parameter group lies in $A$ and $A$
is abelian. Intersecting the definitions with $L$ proves the subgroup identities. The inverse
image of $A$ maps isomorphically to $A$. Composition of its differential with $d$ proves the
tangent assertion. The chain rule for the inclusions of Borels gives the logarithm formula on
both groups. $\square$

**Corollary (restriction of inducing and compact data).** Let $p:\widetilde G\to G$ be the
double cover. For any subgroup $H$ the inverse image of $H\cap L$ in $p^{-1}(L)$ is
$p^{-1}(H)\cap p^{-1}(L)$. If $H\subseteq L$, this identifies it with $p^{-1}(H)$ and
preserves the nonidentity kernel element. Suppose $B\cap K\subseteq L$ and the given genuine
compact type $\mu$ is irreducible on $p^{-1}(B\cap K)$. Its restriction to the Levi compact
group is genuine and irreducible, including on its compact inducing subgroup. The rotation
level bound $1/2$ and the exclusion of the half-turn eigenvalue $-1$ pass to the restricted
type. The logarithm and finite inducing action retain their compact restrictions.

**Proof.** The inverse-image identity follows from membership. The new compact inducing group
maps isomorphically to the old one. Its irreducibility implies irreducibility for every
containing subgroup acting on the same space. The compact inclusion is smooth, the central
kernel element is the same, and the rotations agree pointwise. Differentiation and evaluation
at $\pi$ identify the operators that determine the two bounds. Composing the original
logarithm and finite representation with inclusion gives their restrictions. Identifying the
two finite Cartans therefore gives identical normalized inducing actions, including the root
half-sum in the common coordinates. The identity on equivariant functions intertwines
translations and their differentials. Under the smooth Borel–compact factorization, compact
Frobenius reciprocity gives multiplicity one. This isomorphism of principal series
consequently identifies the distinguished subquotients and transports comparisons between any
two parameters. $\square$

**Corollary (the two parameter comparisons).** Let $\xi$ have dominant imaginary part and
satisfy $\xi=w(-\overline\xi)$. In either the genuine or the linear spherical Levi family,
assume the hypotheses of the corresponding simple-reflection comparison. In the genuine case
these include the normalized Levi root family, finite inducing data, smooth Borel–compact
factorization and compact level bound. In the linear case use the prescribed Borel
differential, Cartan logarithm, rank-one maps, rotations and smooth factorization. The
distinguished Levi subquotients at $\xi$ and $-\overline\xi$ are isomorphic for both the
compact group and the complex Lie algebra.

**Proof.** The retained ambient simple roots with vanishing imaginary coroot value are simple
in the Levi positive system obtained from the original regular Cartan element. In the common
Cartan coordinates the positive-root forms and simple reflections agree. Apply the respective
simple-reflection theorem at each such root and each parameter. In the linear case
differentiation of the smooth factorization gives the required tangent sum. The stabilizer
lemma expresses $w$ as a product of these reflections, since
$\operatorname{Im}(-\overline{\xi})=\operatorname{Im}\xi$. Compact Frobenius reciprocity
supplies the distinguished subquotient at each intermediate parameter. Composing the
isomorphisms proves the result. The same argument applies to any fixed family with
distinguished quotients and the stated simple-reflection isomorphisms. $\square$

**Proposition (exponentials of commuting subspaces).** For a subspace
$V\subseteq\operatorname{Lie}(H)$ write $A_H(V)=\langle\exp_H(V)\rangle$. Suppose the
finite-dimensional real Lie group $H$ covers a Lie group with a faithful smooth representation
in the units of a real Banach algebra. If the finitely many subspaces $V_i$ commute pairwise,
their exponential subgroups commute and
$$
\prod_i A_H(V_i)=A_H\!\left(\sum_i V_i\right).
$$
For every smooth homomorphism $f:J\to H$ of finite-dimensional real Lie groups,
$f(J^0)=A_H(\operatorname{im}df_1)$.

**Proof.** For commuting $X,Y$ the paths $\exp_H(t(X+Y))$ and $\exp_H(tX)\exp_H(tY)$ have the
same projection. This follows from naturality and the exponential identity for commuting
elements of the Banach algebra. Both begin at the identity, so uniqueness of path lifts
identifies them. Interchanging $X,Y$ proves commutation. Applying the identity to a sum, and
then using inclusion of each summand, gives the displayed equality. The exponential of a
neighborhood of zero contains a neighborhood of the identity. Its generated subgroup is open
and closed and lies in $J^0$ by the exponential paths. Hence $J^0=A_J(\operatorname{Lie}J)$,
and naturality gives the assertion for $f$. $\square$

**Corollary.** If connected groups $H_i$ map smoothly to $H$ with pairwise commuting
differential images spanning $\operatorname{Lie}H$, multiplication gives a homomorphism
$\prod_i H_i\to H$ with image $H^0$. For a reductive Lie algebra this applies to the centre
and derived ideal, and within the derived ideal to its simple ideals.

**Proof.** Apply the proposition to the differential images. For a reductive Lie algebra the
centre and derived ideal are complementary. The bracket of two distinct simple ideals lies in
their zero intersection. $\square$

**Proposition (finite product covering).** Let $f_i:H_i\to G$ be continuous homomorphisms from
a finite family of connected Hausdorff groups with pairwise commuting images and finite
kernels. If some $f_c$ is injective and $Z(H_i)$ is finite for $i\ne c$, the kernel of the
multiplication homomorphism $q$ is finite and central. In the Lie group setting of the
preceding corollary, suppose the sum of the differentials is an isomorphism. Then $q:\prod_i
H_i\to G^0$ is a finite covering and a local diffeomorphism. The differential hypothesis holds
when the individual differentials are injective and their images form a direct sum equal to
$\operatorname{Lie}G$.

**Proof.** If $x\in\ker q$, then $f_i(x_i)$ commutes with $f_i(H_i)$ since the other factor
images commute with it and their product is its inverse. The continuous map $h\mapsto[x_i,h]$
takes the connected $H_i$ into the finite discrete group $\ker f_i$, so is identically $1$.
Thus $x_i\in Z(H_i)$. Projection of $\ker q$ to $\prod_{i\ne c}Z(H_i)$ is injective by
injectivity of $f_c$. In product exponential charts the smooth map $q$ has differential
$(X_i)\mapsto\sum_i df_i X_i$. The inverse function theorem and translation give a local
diffeomorphism everywhere. Its image is $G^0$ by the corollary. A surjective local
homeomorphism of topological groups is a covering. The same differential calculation applies
to two factors with their given smooth structures. $\square$

**Corollary (coordinate differentials).** Equip the source either with its product Lie
structure or with the Lie structure pulled back by the multiplication covering. The two
structures agree smoothly. For the projections $p_i$ and inclusions $j_i$, the tangent-space
isomorphisms in these coordinates are
$$
X\longmapsto (dp_i X)_i,\qquad (X_i)_i\longmapsto\sum_i dj_i X_i .
$$
These formulas remain inverse after complexification.

**Proof.** The structures give the same topology. The identity and its inverse are continuous
Lie group homomorphisms and hence smooth. The composite $p_i j_k$ is the identity for $i=k$
and the trivial homomorphism otherwise. The opposite composite formula follows by
differentiating the product of the $j_i p_i$, which is the identity. Scalar extension
preserves both identities. $\square$

**Lemma (finiteness under a covering).** In a commutative square of homomorphisms with finite
kernel downstairs and finite kernel for the projection from the upper source, the upper
homomorphism has finite kernel. If $H\to H_0$ is surjective with finite kernel and $Z(H_0)$ is
finite, $Z(H)$ is finite.

**Proof.** The upper kernel lies over the finite lower kernel. In the second assertion,
surjectivity sends central elements into $Z(H_0)$. Each of the indicated inverse images is
finite. $\square$

**Lemma.** Let $q:G'\to G$ be a group homomorphism. Suppose
$G'=B'K'$ for subgroups $B'$ and $K'$. Let $B,K\subseteq G$ be
subgroups such that $q(B')\subseteq B$, $q(K')\subseteq K$,
$q(B'\cap K')=B\cap K$, and $\ker q\subseteq B'\cap K'$.
Then $q^{-1}(B)=B'$ and $q^{-1}(K)=K'$.

**Proof.** For $x=bk\in q^{-1}(B)$ with $b\in B'$ and $k\in K'$,
we have $q(k)=q(b)^{-1}q(x)\in B\cap K$. Choose $y\in B'\cap K'$
with $q(y)=q(k)$. Then $ky^{-1}\in\ker q\subseteq B'$ and $y\in B'$,
so $k\in B'$ and $x\in B'$. For $x=bk\in q^{-1}(K)$ use
$q(b)=q(x)q(k)^{-1}\in B\cap K$ and the same argument for $b$.
The reverse inclusions are the assumed inclusions on the images.
$\square$

For the specified connected centre and simple factors of a linear Levi,
apply the multiplication theorem with the identity projection on the Levi.
The positive subgroup in each factor is the image of its normalized
Cartan retraction kernel. The Iwasawa factors give the required
factorizations by these subgroups and the original compact subgroups.
The multiplication has finite central kernel, and the Borel and compact
inverse images are the respective products on the given factors.

For an original simple factor, a central element of the real identity
component centralizes the exponential of a regular split-Cartan element.
The centralizer of this exponential is the original split Cartan, which
is abelian. The compact Cartan represents every component, so the
element commutes with the full real group. Faithfulness of the simple
Lie algebra's adjoint action puts this full centre in the finite
compact Cartan. This supplies finiteness and compact containment for
the centre of the connected factor.

**Proposition.** Let $q:\prod_i H_i\to G$ be a surjective continuous
homomorphism from a finite product of Hausdorff topological groups,
given by multiplication of commuting factor homomorphisms. Suppose
$q$ has finite central kernel, one factor is torsion-free, and the
center of each other factor is contained in its compact subgroup
$K_i$. Let $B,K\subseteq G$ be subgroups admitting a continuous
retraction $B\to B\cap K$ onto their discrete intersection. In each
factor let $B_i,K_i$ map into $B,K$, respectively, and suppose that
$H_i=S_iK_i$ for a connected subgroup $S_i\subseteq B_i$. Let $A_i$
be connected subgroups such that
$$
B_i\cap K_i=Z_{H_i}(A_i)\cap K_i,
\qquad
B\cap K=Z_G(q(\prod_i A_i))\cap K,
$$
where $Z_H(A)$ is the centralizer of $A$ in $H$. Then
$$
q^{-1}(B)=\prod_i B_i,\qquad
q^{-1}(K)=\prod_i K_i,\qquad
q\bigl(\prod_i(B_i\cap K_i)\bigr)=B\cap K.
$$

**Proof.** Each kernel coordinate has finite order. Its coordinate in
the torsion-free factor is the identity, and every other coordinate
lies in the center of its factor. Thus $\ker q\subseteq \prod_i K_i$.
Since $\prod_i S_i$ is connected and maps into $B$, its image under
the composite with the Cartan retraction is trivial. For $q(sk)\in K$
with $s\in\prod_i S_i$ and $k\in\prod_i K_i$, we have
$q(s)\in B\cap K$. The retraction is the identity on this intersection,
so $q(s)=1$, hence $s\in\prod_i K_i$. This proves the equality for $K$.

The inverse image of $Z_G(q(\prod_i A_i))$ is the centralizer of
$\prod_i A_i$. Indeed, for a fixed element of that inverse image,
its commutator with a variable element of the connected group
$\prod_i A_i$ takes values in the discrete finite kernel, so it is
constant and equals the identity. The centralizer is the product of
the coordinate centralizers. Intersecting with $q^{-1}(K)$ proves
the inverse-image equality for $B\cap K$, and surjectivity yields
the stated image equality. The preceding lemma then gives the
equality for $B$. $\square$

**Lemma.** Let $p$ be a smooth homomorphism with bijective
differential, and let $q$ be its smooth restriction in a
commutative square with injective inclusion differentials.
If the source inclusion image is the inverse image of the
target inclusion image under $dp$, then $dq$ is bijective.

**Proof.** Composing with the source inclusion and $dp$ proves
injectivity of $dq$. For surjectivity, lift the ambient image
of a target tangent vector by $dp$. The inverse-image identity
puts the lift in the source inclusion image. The commuting
square and injectivity of the target inclusion differential
then identify the image under $dq$ with the prescribed vector.
$\square$

The argument for the centralizer also gives the compact Cartan
identity on a covering group. If $p:E\to G$ has finite kernel and
$A_E\subseteq E$ is connected, then the inverse image of
$Z_G(p(A_E))\cap K$ is $Z_E(A_E)\cap p^{-1}(K)$.

**Corollary (Cartans and inducing subgroups of the factors).** Suppose a reductive Levi Lie
algebra is the direct sum of its centre and its simple derived ideals. Let the factor
differentials be injective with these images, and suppose they send the factor Cartans into
the abelian Levi Cartan. The latter is the sum of their images. Consequently its exponential
subgroup is the image of the product of the exponential subgroups of the factor Cartans.

**Proof.** Write a Levi Cartan vector as a sum of factor vectors and bracket it with the
Cartan of a single factor. All other summands commute with that factor. Injectivity shows that
the chosen summand centralizes its factor Cartan and hence belongs to it, since the Cartan is
self-normalizing. The claim about exponential subgroups follows from the proposition on
commuting subspaces and naturality. $\square$

**Proposition (maps of simple factors).** Let $f:H\to G$ be a smooth homomorphism from a
connected split simple real group. Suppose that $f$ carries the chosen rank-one homomorphism
for each simple root to an ambient rank-one homomorphism positive for the ambient Borel $B$.
Assume the specified positive root decompositions for the Borel Lie algebras and compatibility
of the rank-one maps with the Cartan involutions. Then the connected positive inducing
subgroup with these tangent directions maps into $B$, and the compact fixed subgroup maps into
the ambient fixed subgroup. These inclusions pull back through a commuting square of
coverings.

**Proof.** Differentiating the rank-one squares on diagonal and upper matrix units puts the
simple coroots in the ambient Cartan and the positive simple root vectors in
$\operatorname{Lie}B$. A Cartan element strictly positive on the simple roots is positive
precisely on the positive roots. The inverse image of $\operatorname{Lie}B$ contains all their
root spaces by [[node:root_data.split_cartan_lie_basis|generation by the simple root vectors]]. Thus it contains the tangent directions of the positive
subgroup. In particular the kernel of the Borel retraction to a discrete compact Cartan is
open and has the full Borel Lie algebra. Connectedness and generation by exponentials give the
group inclusion. On both positive and negative simple generators the involution identity
follows from compatibility with negative transpose. These generators span the Lie algebra
under brackets, so the Lie homomorphisms agree. Since $H$ is connected the group homomorphisms
agree as well. Taking inverse images, and differentiating the square for the Cartan
directions, gives the lifted assertions. $\square$

**Proposition (connected pullbacks).** Pull the ambient double cover back to a connected
simple factor $H_i$ of the Levi and take the identity component $E_i$ of the pullback. The
projection $p_i:E_i\to H_i$ is surjective with kernel of order at most two. The second
projection gives a smooth map to the covering Levi, whose differential image is the inverse
image of the given simple ideal under the covering differential. A split pullback identifies
$E_i$ with $H_i$ over the base, and a pullback isomorphic to the prescribed connected double
cover identifies $E_i$ with that cover.

**Proof.** The pullback is locally homeomorphic to $H_i$, hence locally connected. Its
identity component is open and projects to an open subgroup of the connected $H_i$. The kernel
lies in the original double kernel. Pullback of the Lie atlas makes $p_i$ a local
diffeomorphism and makes the second projection smooth by the commuting square. Differentiation
of that square gives the image assertion. In the split case the image of a continuous section
through the identity is connected and open, hence also closed, and equals the identity
component. In the connected case the whole pullback is its identity component. The algebraic
isogeny has central kernel, preserved by composition with the closed Levi inclusion. The
finite compact Cartan contains the centre of the base simple factor. The finiteness lemma
gives finite kernels for the lifted factor maps and finite centres contained in the inverse
compact subgroups. $\square$

**Corollary (the lifted Levi product).** Use the second projections from these connected
pullbacks together with the connected pullback of the simply connected split centre. Suppose
the factor differentials downstairs identify the centre and simple ideals of the Levi, the
split central factor is torsion-free and embeds, and the inducing, compact and connected
Cartan subgroups satisfy the preceding product and centralizer hypotheses. The product covers
the identity component of the covering Levi, with finite central kernel. Its inverse images of
the inducing and compact subgroups are the respective products. The exponential subgroup of
its Levi Cartan is the image of the product of the factor Cartan exponential subgroups.

**Proof.** The split centre lifts by the identity-preserving section over a simply connected
group. Its connected pullback is isomorphic to the base, so its lift is injective and the
source is torsion-free. The differential isomorphisms of the covers transport the direct sum
and the Cartans. Apply the finite product covering, the subgroup inverse-image proposition and
the Cartan corollary to these same maps. For a connected lifted Cartan subgroup, an element
centralizing its projection centralizes the subgroup. Its commutator takes values in a finite
discrete kernel and is $1$ at the identity. This supplies the required compact centralizer
identity upstairs. $\square$

**Corollary (lifted Cartan retractions).** Suppose each base Borel has a Cartan retraction
onto its discrete compact Cartan with simply connected, locally path-connected kernel, and
smooth Borel–compact factors with positive factor in that kernel. On the inverse image of each
Borel there is a retraction to its intersection with the inverse compact group which projects
to the given retraction. Its kernel is simply connected and locally path-connected. The factor
subgroups have the lifted smooth decompositions, compact inverse compact groups and discrete
inverse compact Cartans.

**Proof.** The identity-preserving section of the covering over the positive kernel is a
homomorphism by uniqueness of the lift of multiplication. Its image maps isomorphically to
that kernel. Removing this lifted positive factor from an element over the Borel leaves an
element above its compact Cartan. The positive image is normal in the lifted Borel.
Conjugation gives another lift of the corresponding conjugation on the connected kernel,
agreeing at the identity. Thus the compact factor defines the retraction, with the asserted
kernel. Pulling back the Lie atlases gives smooth lifts of the given factors. The inverse
image of a compact group under a finite covering is compact, and the inverse image of a
discrete subgroup is discrete. The product therefore uses the same retractions and
factorizations in every coordinate. $\square$
