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
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviGenuineReflection
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviGenuineOrbit
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviLinearReflection
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviLinearOrbit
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
  - Langlands.RealCoveringGroups.jointCompactTypeSubquotientsEquivalent_genuineLevi_simpleReflection
  - Langlands.RealCoveringGroups.jointCompactTypeSubquotientsEquivalent_genuineLevi_negConj
  - Langlands.RealCoveringGroups.jointCompactTypeSubquotientsEquivalent_linearLevi_simpleReflection
  - Langlands.RealCoveringGroups.jointCompactTypeSubquotientsEquivalent_linearLevi_negConj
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

**Proposition.** Let $J$ be a real Lie subgroup whose differential
image is the imaginary-parameter Lie centralizer for $\nu$. Let
$\alpha$ be a root whose coroot has real $\nu$-value. Suppose
$\phi\colon\mathfrak{sl}_2(\mathbb R)\to\mathfrak g$ takes the upper
and lower generators into the root spaces for $\alpha$ and
$-\alpha$, respectively. Then the image of $\phi$ lies in the Lie
centralizer. Every smooth homomorphism $\Phi\colon\mathrm{SL}_2(\mathbb
R)\to G$ with differential $\phi$ factors smoothly through $J$.
For a smooth homomorphism $i\colon K\to G$, a normalized root rotation
in $K$ with projected generator $\phi(E-F)$ takes values in
$i^{-1}(J)$. If that inverse image has an immersed Lie subgroup
structure, the restricted rotation is smooth with the same
projected generator.

**Proof.** The roots $\alpha$ and $-\alpha$ vanish on the
Killing-form dual of the imaginary part. The images of the upper
and lower generators therefore commute with that dual, as does their
bracket. These three matrices span $\mathfrak{sl}_2(\mathbb R)$.
The differential image of $\Phi$ lies in that of $J$, and the local
exponential followed by connectedness of $\mathrm{SL}_2(\mathbb R)$
gives the group image inclusion. The resulting homomorphism to $J$
is continuous and hence smooth. The projected compact rotation is
the exponential of a multiple of $\phi(E-F)$. Naturality of the
exponential puts each projected value in $J$. The rotation into
the inverse image is continuous and is smooth by the immersion
hypothesis. Its projection to $G$ is unchanged, so the projected
generator agrees. $\square$

**Lemma.** For any complex inducing parameter $\nu$ and any base
$\Delta$ of the roots, there is a Weyl translate of $\nu$ whose
imaginary part is nonnegative on all simple coroots of $\Delta$.

**Proof.** Write $f=\operatorname{Im}\nu$. Choose $w\in W$ maximizing
$\sum_{\beta>0} f((w\beta)^\vee)$. For $\alpha\in\Delta$, replacing
$w$ by $ws_\alpha$ negates the term $f((w\alpha)^\vee)$ and permutes
the other terms. Maximality gives $f((w\alpha)^\vee)\geq 0$. In the
original inducing parameter action these are the imaginary simple
coroot evaluations of $w^{-1}\cdot\nu$. $\square$

**Proposition.** Let $\Phi$ be a finite reduced crystallographic root
system with base $\Delta$ and Weyl group $W$. Let $f$ be a real linear
functional on the coroot space with $f(\alpha^\vee)\geq 0$ for every
$\alpha\in\Delta$. Then the stabilizer of $f$ in $W$ is generated by
the reflections $s_\alpha$ for which $\alpha\in\Delta$ and
$f(\alpha^\vee)=0$.

**Proof.** The reflection formula shows that every indicated reflection
fixes $f$. Conversely, let $w\in W$ fix $f$. If $w\ne 1$, there is a simple
root $\alpha$ such that $w\alpha$ is negative. Every positive coroot is
a nonnegative integral combination of simple coroots. Thus
$f(\alpha^\vee)\geq 0$ and $f((w\alpha)^\vee)\leq 0$. The stabilizer
condition equates these two values, so both vanish. Right multiplication
by $s_\alpha$ preserves $f$ and decreases by one the number of positive
roots sent to negative roots. Induction on that number proves that $w$
belongs to the indicated subgroup. $\square$

**Corollary.** Suppose the imaginary part of a complex inducing parameter
$\nu$ is dominant and $\nu=w\cdot(-\overline{\nu})$ for some $w\in W$.
Then $w$ belongs to the subgroup generated by the simple reflections
of the imaginary-parameter Levi. For a fixed family of representations
of this Levi having distinguished quotients at all parameters, an
isomorphism for the compact and Lie algebra actions at each such simple
reflection gives an isomorphism of the distinguished quotients at
$\nu$ and $-\overline{\nu}$.

**Proof.** Taking imaginary parts shows that $w$ fixes
$\operatorname{Im}\nu$. The proposition gives an expression for $w$
in the indicated simple reflections. Compose the isomorphisms along
that expression and use uniqueness of the distinguished quotient at
each intermediate parameter. $\square$

Let \(G\) be a finite-dimensional real Lie group with Lie algebra
\(\mathfrak g\). For \(Z\in\mathfrak g\), let \(C_Z\) be the centralizer
in \(G\) of \(\{\exp(tZ):t\in\mathbb R\}\). By the ambient tangent set
at the identity of a subgroup we mean the velocities at zero of ambient
curves through the identity whose images lie in the subgroup.

**Proposition.** An element \(g\) belongs to \(C_Z\) if and only if
\(\operatorname{Ad}(g)Z=Z\). If \(G\) admits a faithful smooth
representation into the units of a real Banach algebra, the ambient
tangent set of \(C_Z\) is \(\{X\in\mathfrak g:[Z,X]=0\}\).

**Proof.** Conjugation transports \(\exp(tZ)\) to
\(\exp(t\operatorname{Ad}(g)Z)\). Equality of the two curves implies equality
of their derivatives at zero. Conversely, equality of the generators gives
equality of the curves. Let \(r\) be the faithful representation. If
\(\gamma\) is a curve in \(C_Z\) with velocity \(X\) at the identity,
then \(r(\gamma(t))\) commutes with \(dr(Z)\). Differentiation at zero
gives \([dr(X),dr(Z)]=0\). The differential is injective because the
kernel is trivial. Thus \([Z,X]=0\). Conversely, if the bracket vanishes,
the two generators commute in the faithful representation and hence so do
their exponentials. The curve \(t\mapsto\exp(tX)\) belongs to \(C_Z\).
\(\square\)

**Corollary.** For the original real-point group of a smooth affine real
algebraic group with semisimple Lie algebra, take \(Z=H_\nu\), the
[[node:unitary_shimura.imaginary_parameter_centralizer|Killing-form dual of the imaginary part]]
relative to a splitting Cartan. The ambient tangent set of \(C_{H_\nu}\)
is the Lie centralizer of \(H_\nu\).

**Proof.** The real-point group admits a faithful continuous matrix
representation. A continuous homomorphism between finite-dimensional real
Lie groups is smooth. Apply the proposition. \(\square\)

The identification with the algebraic standard Levi subgroup and its
simple factors is a separate assertion.

**Proposition.** Suppose that the Lie algebra of \(G\) is semisimple and
that \(\mathfrak a\) is a splitting Cartan subalgebra. Let
\(\nu\colon\mathfrak a\to\mathbb C\) be real-linear. If \(g\in G\)
normalizes \(\mathfrak a\) and
\[
\nu\circ\operatorname{Ad}(g)|_{\mathfrak a}=-\overline{\nu},
\]
then \(g\in C_{H_\nu}\).

**Proof.** Taking imaginary parts shows that the restriction of
\(\operatorname{Ad}(g)\) to \(\mathfrak a\) preserves
\(\operatorname{Im}\nu\). The
[[node:unitary_shimura.imaginary_parameter_centralizer|Killing form calculation]]
therefore gives \(\operatorname{Ad}(g)H_\nu=H_\nu\). Equivariance of
the exponential under conjugation shows that \(g\) commutes with
\(\exp(tH_\nu)\) for every \(t\in\mathbb R\). \(\square\)

**Corollary.** Let $c\colon\mathfrak a\xrightarrow{\sim} A$ be the
real linear identification with the inducing coordinates, and let
$\nu\colon A\to\mathbb C$ be a real-linear parameter. For a Weyl
element $w$, write $w^\vee$ for the coweight action on $\mathfrak a$.
The inducing parameter action is
$w\cdot\nu=\nu\circ c\circ w^\vee\circ c^{-1}$.
If $\nu=w\cdot(-\overline\nu)$, every $g\in G$ inducing $w^\vee$
on $\mathfrak a$ belongs to $C_{H_{\nu\circ c}}$.

**Proof.** Precompose the parameter identity with $c$ and apply
negative conjugation. Its involutivity gives
$(\nu\circ c)\circ w^\vee=-\overline{\nu\circ c}$.
The preceding proposition applies to $\nu\circ c$. $\square$

**Corollary.** Under the hypotheses of the preceding corollary,
suppose that each root reflection on $\mathfrak a$ is induced by
the adjoint action of an element of the chosen compact subgroup
$K$. Then there exists $k\in K\cap C_{H_{\nu\circ c}}$ inducing
$w^\vee$ on $\mathfrak a$.

**Proof.** The root reflections generate the Weyl group. A product
of their compact representatives therefore induces $w^\vee$. Its
membership in $C_{H_{\nu\circ c}}$ follows from the preceding
corollary. $\square$

**Proposition.** Let $i\colon K_0\to L$ and $j\colon L\to G$ be
smooth Lie group homomorphisms, and suppose that $dj$ is injective.
Let $\psi\colon\mathfrak{sl}_2(\mathbb R)\to\mathfrak l$ be a Lie
homomorphism and set $\phi=dj\circ\psi$. If a smooth one-parameter
subgroup $r\colon\mathbb R\to K_0$ has derivative under $j\circ i$
equal to $\phi(E-F)$, then its derivative under $i$ is $\psi(E-F)$.
Here $E$ and $F$ are the upper and lower off-diagonal matrix units.

**Proof.** By the chain rule, applying $dj$ to the derivative under
$i$ gives $\phi(E-F)=dj(\psi(E-F))$. Injectivity gives the equality.
$\square$

**Lemma.** Let $B,J,K$ be subgroups of $G$, and let $r_J$ be the
restriction to $J\cap K$ of a rotation $r$ in $K$. If $r(\pi)\in B$,
then $r_J(\pi)\in B\cap J$. If every element of $B\cap K$ conjugates
$r(t)$ to $r(t)$ or to $r(-t)$ with a sign independent of $t$, the same
holds for every element of $B\cap J\cap K$ acting on $r_J$.

**Proof.** The restricted rotation has image $r$ in $G$. The endpoint
therefore belongs to both $B$ and $J$. For $x\in B\cap J\cap K$, apply
the given conjugation identity to its image in $B\cap K$. Both sides
belong to $J\cap K$, whose inclusion in $G$ is injective. $\square$

**Corollary.** The derivative of the restricted rotation at zero
exhibits $\psi(E-F)$ in the image of the compact subgroup differential.
Together with the Cartan, root-space, and involution identities for
$\psi$, this gives the normalized root homomorphism on the Levi.
If the rotation is transported by an injective smooth group homomorphism
onto the original curve, the one-parameter law follows by injectivity
and the projected derivative follows from equality of the projected
curves.

**Proof.** Apply the chain rule to the compact subgroup homomorphism
and the restricted curve at zero. The transported derivative is the
same because the projected curves agree pointwise. $\square$

**Proposition.** Under the indicated Lie subgroup, Cartan, and
involution hypotheses, the original normalized root family restricts
to a normalized root family for the imaginary-parameter Levi.
For each Levi root, the corresponding compact rotation maps
pointwise to the original compact rotation, its value at $\pi$
belongs to the finite Cartan of the Levi cover, and its integrated
rank-one homomorphism maps to the original integrated homomorphism.

**Proof.** Use the root bijection to associate to each Levi root a
retained ambient root. The original compact rotation projects to
the exponential of the ambient compact generator, which is the
image of the Levi generator. Exponential naturality places that
projection in the Levi. The resulting continuous one-parameter
subgroup of the Levi compact cover is smooth. Differentiation under
the injective Levi differential gives the original generator and
therefore the prescribed Levi normalization. The endpoint belongs
to the restricted finite Cartan by the subgroup inverse-image
identity. The integrated homomorphism factors through the Levi
because its source is connected and its differential has image in
the Levi Lie algebra. Its differential is the restricted rank-one
homomorphism by injectivity of the Levi differential. These
constructions for all the roots give the asserted family. $\square$

**Proposition.** Suppose the restricted genuine Levi family has the
smooth Borel–compact factorization, finite inducing data, and
compact level bound of the genuine simple-reflection theorem.
For each ambient simple root whose coroot has real parameter,
the distinguished Levi subquotients at any parameter $\xi$ and
at its reflection in that root are isomorphic for both actions.
The Levi principal series use the retained ambient positive-root
forms in the common Cartan coordinates.

**Proof.** The root bijection takes the ambient simple root to
a simple root for the induced Levi positive system. The image
of the original regular Cartan element under the inverse Cartan
isomorphism defines this system. Apply the genuine reflection
theorem to the normalized Levi family. The positive-root forms
and the reflected parameter agree with their ambient formulas
in the common inducing coordinates. $\square$

**Proposition.** Suppose that $\vartheta$ is a smooth involutive
automorphism of $G$ whose differential acts by $-1$ on the split Cartan
Lie algebra $\mathfrak a$. Let $H_\nu\in\mathfrak a$ be the Killing-form
dual of $\operatorname{Im}\nu$, and suppose that the centralizer
$L=C_{H_\nu}$ has a Lie group structure with the subspace topology.
Then $\vartheta$ restricts to a smooth involution of $L$, and the
differential of the inclusion intertwines the two Lie algebra involutions.

**Proof.** Naturality of the exponential gives
$\vartheta(\exp(tH_\nu))=exp(-tH_\nu)$ for every $t\in\mathbb R$.
Applying $\vartheta$ to the defining commutation relations proves
that it preserves $L$. The inverse of the restriction is itself.
Differentiate its commutation with the inclusion at the identity.
$\square$

**Proposition.** In the preceding notation, let $B\subseteq G$ be
the original Borel subgroup, let $A=B\cap\vartheta(B)$, let
$K=G^\vartheta$, and let $M=A\cap K$. Suppose that $A$ is abelian,
that its inclusion identifies its Lie algebra with $\mathfrak a$,
and that the subgroups carry the corresponding Lie group structures
with the subspace topologies. Then $A\subseteq L$. The Cartan, fixed
compact subgroup, and compact Cartan intersection defined using
$B\cap L$ and $\vartheta|_L$ are the inverse images of $A$, $K$, and
$M$ in $L$. If $d$ is the injective differential of $L\hookrightarrow G$,
the Cartan inclusion in $L$ has differential image $d^{-1}(\mathfrak a)$.

**Proof.** Lift $H_\nu$ to the Lie algebra of $A$ and exponentiate.
Naturality shows that $\exp(tH_\nu)$ belongs to $A$ for every $t$,
so it commutes with $A$. The three subgroup identities follow by
restricting the definitions to $L$ and using $\vartheta(L)=L$.
The inverse image of $A$ in $L$ is smoothly isomorphic to $A$ since
$A\subseteq L$. The composite of its inclusion with $L\hookrightarrow G$
therefore has differential image $\mathfrak a$. Injectivity of $d$
gives the claimed preimage and injectivity of the Cartan inclusion
differential. $\square$

**Corollary.** Let $q$ denote the inclusion of the Levi Borel in the
original Borel, and let $e$ be the Cartan isomorphism induced by the
Levi differential. If the original logarithm has differential $c$ on
the Cartan directions of the original Borel, the restricted logarithm
has differential $c\circ e$ on the Cartan directions of the Levi Borel.
The assertion holds also for the corresponding Borel subgroups of the
double cover, using the projected inclusions.

**Proof.** The two composites of the Borel inclusions and the Levi
inclusion agree. Differentiate this identity at the identity to
identify the corresponding Cartan directions. The chain rule for the
logarithm composed with $q$ then gives the stated formula. $\square$

**Corollary.** Let $p\colon\widetilde G\to G$ be the original double
cover. For every subgroup $H$ of $G$, the inverse image of $H\cap L$
under $p|_{p^{-1}(L)}$ is $p^{-1}(H)\cap p^{-1}(L)$.
If $H\subseteq L$, projection to the original covering group identifies
this subgroup with $p^{-1}(H)$ and preserves the distinguished
nonidentity element of $\ker p$.

**Proof.** For $x\in p^{-1}(L)$, membership in the first subgroup is
equivalent to $p(x)\in H$. If $H\subseteq L$, every $x\in p^{-1}(H)$
already lies in $p^{-1}(L)$. The nonidentity element of $\ker p$
maps to itself under the identification. $\square$

**Corollary.** Suppose that $B\cap K\subseteq L$ and that the compact
representation $\mu$ is genuine and irreducible on the inverse
image of $B\cap K$. Its restriction to the inverse image of $K\cap L$
is genuine and is irreducible on the compact inducing subgroup of
the Levi cover. Restrict the original finite projection and split
logarithm to the Levi Borel, expressing the finite projection in
the finite Cartan of the Levi cover via the preceding identification.
If the original logarithm vanishes on the compact inducing subgroup
and the original finite inducing representation agrees with $\mu$
there, these identities hold for the restricted data.

**Proof.** The compact inducing subgroup of the Levi cover maps
isomorphically onto the original one, and the inclusion of covering
compact groups preserves the distinguished kernel element.
Pullback along that isomorphism preserves irreducibility.
The identities for the inducing maps follow by composition with
the inclusion of the compact inducing subgroup. $\square$

With the given smooth compact inclusion and the restricted root
rotations, the same compact representation is smooth and
irreducible on the Levi compact subgroup. Its restriction to
the intersection of the Levi Borel and compact subgroups is
irreducible. This intersection and its inverse image in the
compact subgroup are canonically isomorphic. Intertwining of
each restricted rotation and its ambient rotation identifies
the corresponding infinitesimal operators and half-turns.
Consequently the bound $1/2$ and the exclusion of the
eigenvalue $-1$ pass to the Levi compact representation.

**Corollary.** Expressing the finite projection and representation
either in the ambient finite Cartan or in its isomorphic inverse
image in the Levi gives the same normalized inducing representation
on the Levi Borel. The resulting normalized principal series are
isomorphic by the identity on the values of their equivariant
functions, and this isomorphism intertwines the compact and Lie
algebra actions.

**Proof.** The finite Cartan isomorphism applied to the restricted
finite projection gives the original finite projection restricted to
the Levi Borel. The split logarithm and the positive-root half-sum are
expressed in the common Cartan coordinates. Thus the two actions on
the inducing space agree. The identity on function values commutes
with right translations and their differentials. $\square$

**Corollary.** Assume smooth Borel–compact factorization for the Levi
and the compact compatibility identities above. If the distinguished
subquotients at two parameters are isomorphic for the series written
using the finite Cartan of the Levi, then they are isomorphic for the
series written using the restricted ambient inducing maps.

**Proof.** Compact Frobenius reciprocity and irreducibility on the
compact inducing subgroup give multiplicity one at both parameters.
At each parameter the principal-series isomorphism conjugates the
algebras generated by the compact and Lie algebra actions.
It therefore carries simple subquotients containing the prescribed
compact type to simple subquotients containing the same type.
Uniqueness of the distinguished subquotient gives the equivalence
at each parameter. Compose these equivalences with the given
comparison. $\square$

**Proposition.** Let $J$ be the imaginary-parameter Levi in the linear
group, and let $\alpha$ be a retained ambient simple root. Assume the
smooth Levi product factors, the prescribed Borel differential and
Cartan logarithm, and the linear rank-one homomorphism and rotation
conditions for $\alpha$. The distinguished spherical subquotients of
the normalized principal series of $J$ at $\xi$ and $s_\alpha\xi$ are
isomorphic for the compact group and complex Lie algebra actions.

**Proof.** Under the Cartan identification, the retained ambient
positive roots are the positive roots of $J$, and $\alpha$ restricts to
a simple root of $J$. Its intrinsic reflection agrees with the ambient
reflection on the common inducing parameter space. Differentiating the
smooth product factorization gives the tangent sum of the Borel and
compact subgroups of $J$. Apply the spherical simple-reflection
comparison to $J$ and express its two parameters in the common Cartan
coordinates. $\square$

**Proposition.** Suppose that the inducing parameter $\xi$ has dominant
imaginary part and that $\xi=w(-\overline{\xi})$ for an ambient Weyl
element $w$. Under the normalized genuine Levi root-family and inducing
hypotheses, the distinguished subquotients of the genuine Levi principal
series at $\xi$ and $-\overline{\xi}$ are isomorphic for both actions.

**Proof.** The imaginary parts of $\xi$ and $-\overline{\xi}$ coincide.
Hence $w$ fixes the dominant imaginary part. Its stabilizer is generated
by the ambient simple reflections in the coroots on which that part
vanishes. Each of these reflections gives the genuine Levi comparison
for every parameter in the fixed Levi principal series family. The
distinguished subquotient exists at every intermediate parameter by
compact Frobenius reciprocity and the smooth factorization. Compose the
comparisons along an expression for $w$ in these reflections. $\square$

**Corollary.** Under the corresponding linear Levi hypotheses, if $\xi$
has dominant imaginary part and $\xi=w(-\overline{\xi})$, the distinguished
spherical subquotients of the linear Levi principal series at $\xi$ and
$-\overline{\xi}$ are isomorphic for both actions.

**Proof.** The same Weyl stabilizer is generated by the simple
reflections in the vanishing coroots. Smooth Borel–compact factorization
gives the distinguished spherical subquotient at each intermediate
parameter. The linear simple-reflection comparison applies to each
generator and the isomorphisms compose. $\square$

**Proposition.** Let $p\colon H\to H_0$ be a smooth covering
homomorphism of finite-dimensional real Lie groups, and suppose $H_0$
admits a faithful smooth representation in the unit group of a real
Banach algebra. Let $V,W$ be subspaces of $\operatorname{Lie}(H)$ with
$V+W=\operatorname{Lie}(H)$ and $[V,W]=0$. For a subspace $S$, let $H_S$
be the subgroup generated by $\exp_H(S)$. Then $H_V$ and $H_W$ commute
elementwise and multiplication maps $H_V\times H_W$ onto the identity
component of $H$. In particular, when the solvable radical is central,
this applies to the center and the derived ideal of $\operatorname{Lie}(H)$.

**Proof.** For $X\in V$ and $Y\in W$, the curves
$t\mapsto\exp_H(t(X+Y))$ and $t\mapsto\exp_H(tX)\exp_H(tY)$ have the same
projection to $H_0$. Indeed, the exponential commutes with smooth
homomorphisms and the exponential of the sum of commuting elements in a
Banach algebra is the product of the exponentials. Both curves take the
value $1$ at $0$, so uniqueness of lifts identifies them. Interchanging
$X$ and $Y$ gives commutation of the generating exponentials, hence of
the two subgroups. Their product contains the image of the full
exponential map, by $V+W=\operatorname{Lie}(H)$. It is therefore an open
subgroup and contains the identity component. Conversely every generator
of either subgroup is joined to the identity by its exponential path.
For the last assertion, the center and derived ideal of a
finite-dimensional real Lie algebra with central solvable radical are
complementary, and the center commutes with the derived ideal. $\square$

**Proposition.** Let $f\colon J\to H$ be a smooth homomorphism of
finite-dimensional real Lie groups. Then $f(J^0)$ is the subgroup of
$H$ generated by the exponentials of the image of $df_1$.

**Proof.** The subgroup generated by $\exp_J(\operatorname{Lie}(J))$
lies in $J^0$, since every generating exponential is joined to the
identity by its exponential path. It is open by the local inverse
theorem for the exponential at zero. Every open subgroup is closed,
so this subgroup contains $J^0$. Apply $f$ to its generators and use
$f(\exp_J X)=\exp_H(df_1X)$ for every $X\in\operatorname{Lie}(J)$.
$\square$

**Proposition.** Let $H$ be a reductive covering group as in the
preceding product proposition, and put $\mathfrak d=[\operatorname{Lie}(H),
\operatorname{Lie}(H)]$. For each simple ideal $\mathfrak d_i$ of
$\mathfrak d$, let $H_i$ be the subgroup generated by
$\exp_H(\mathfrak d_i)$. Distinct $H_i$ commute elementwise, and the
subgroups $H_i$ together generate the subgroup generated by
$\exp_H(\mathfrak d)$.

**Proof.** The semisimple Lie algebra $\mathfrak d$ is the sum of its
simple ideals. Distinct simple ideals have zero intersection, and their
bracket lies in that intersection. Thus their generating exponentials
commute by the lifted exponential identity. Each $X\in\mathfrak d$ is
a finite sum of elements from distinct simple ideals. Repeated use of
the same identity expresses $\exp_H(X)$ as a product of the corresponding
exponentials. The reverse inclusion follows from
$\mathfrak d_i\subseteq\mathfrak d$ for each $i$. $\square$

**Proposition.** Let $G$ be a finite-dimensional real Lie group admitting
a smooth covering homomorphism onto a faithfully linear Lie group. Let
$f_i:H_i\to G$ be a finite family of smooth homomorphisms from connected
real Lie groups. Suppose their differential images at the identity
commute in pairs and span the Lie algebra of $G$. Then the images of
the homomorphisms commute in pairs, and their multiplication defines
a homomorphism from $\prod_i H_i$ onto $G^0$.

**Proof.** Since $H_i$ is connected, its image under $f_i$ is generated
by the exponentials of the differential image. These subgroups commute
in pairs by the identity for exponentials of commuting elements.
The image of their multiplication is the subgroup that they generate.
By the same identity this is the exponential subgroup of the sum of
the differential images. That sum is the full Lie algebra, whose
exponential subgroup is $G^0$. $\square$

**Proposition.** Let $f_i:H_i\to G$ be a finite family of homomorphisms
from connected Hausdorff topological groups with pairwise commuting
images. Suppose that every $f_i$ has finite kernel. Suppose that for a
specified index $c$, the map $f_c$ is injective and the center of $H_i$
is finite for every $i\ne c$. Then the multiplication homomorphism
$\prod_i H_i\to G$ has finite central kernel.

**Proof.** For an element of the kernel, the image of each coordinate
commutes with that factor's entire image. Indeed conjugation of an
element supported at that coordinate leaves the image of the product
unchanged, and the other coordinates commute with that element. The
commutator with the coordinate is therefore a continuous function on
the connected factor with values in a finite discrete kernel. It is
constant, and evaluation at the identity shows that the coordinate
is central. Projection from the multiplication kernel to the product
of the centers for $i\ne c$ is injective. Two elements with the same
projection have quotient supported at $c$, where injectivity of $f_c$
forces the quotient to be trivial. The target of this projection is
finite. $\square$

**Proposition.** In the preceding situation suppose that the sum of
the differentials is a linear isomorphism. Then multiplication is
a local homeomorphism. When the target is connected, it is a covering
map.

**Proof.** Use the product of exponential charts at the source
identity. In these coordinates multiplication is the target
exponential composed with the sum of the differentials, by naturality
and commutation of exponentials. Since the sum is a linear
isomorphism, this supplies a local homeomorphism at the identity.
Translation supplies the same conclusion at every point. The image
is an open subgroup, so it is the entire connected target. A
surjective local homeomorphism that is a group homomorphism is a
covering map. $\square$

The differential sum in this proposition is bijective if each factor
differential is injective and the differential images form an
independent family spanning the target Lie algebra. Indeed each
source tangent space is isomorphic to its image, and summation
identifies the direct sum of these images with the target Lie algebra.

**Corollary.** Give the product of the factor groups the manifold
structure pulled back along the local homeomorphism to the Levi
identity component. The multiplication map is a local diffeomorphism.
Each coordinate projection and each factor inclusion is smooth.

**Proof.** Pullback along the multiplication homomorphism gives a
Lie group structure with the original product topology. Each
coordinate projection and factor inclusion is a continuous
homomorphism of finite-dimensional real Lie groups, hence smooth.
$\square$

**Lemma.** Write $p_i$ for the projection of a finite product Lie
group onto its $i$th factor and $j_i$ for the inclusion of that factor.
If these homomorphisms are smooth, then every tangent vector $X$ at
the identity satisfies
$$
  X=\sum_i (\mathrm d j_i)(\mathrm d p_i)(X).
$$

**Proof.** The product of the maps $j_i\circ p_i$ is the identity
map. Every factor preserves the identity, where the differential
of multiplication is addition in the two tangent coordinates.
The chain rule gives the displayed identity. $\square$

The tuple of projection differentials is surjective over $\mathbb R$
and after complexification. Indeed $p_j\circ j_i$ is trivial for
$j\ne i$ and $p_i\circ j_i$ is the identity. The differentials
satisfy the corresponding zero and identity relations, which
persist under complexification. In each case a preimage of a
tuple of factor directions is the sum of their images under the
inclusion differentials.

With connected factors and finite central kernel as above, the map
with codomain restricted to $G^0$ is a finite covering. Indeed the
range equals $G^0$ and is open by the local homeomorphism property.
Restriction of the codomain to this open range preserves that
property, gives surjectivity, and preserves the kernel.

For two factors with their given smooth Lie structures, multiplication
is a smooth homomorphism. At the identity of the product, its two
partial differentials are the differentials of the factor maps. If
their sum is bijective, the inverse function theorem gives a local
diffeomorphism at the identity, and translations give a local
diffeomorphism everywhere.

For a homomorphism between covering groups lying over a homomorphism
with finite kernel, the lifted homomorphism has finite kernel when the
source covering projection has finite kernel. The lifted kernel is
contained in the inverse image of the kernel downstairs. Moreover the
center of a group admitting a surjective homomorphism with finite
kernel to a group with finite center is finite. Every central element
maps to the center by surjectivity, so the center is contained in the
inverse image of a finite subgroup.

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

For a subspace $V$ of a Lie algebra, write $A(V)$ for the subgroup
generated by its exponentials. Suppose the factor groups and $G$
are finite-dimensional real Lie groups and $G$ covers a faithfully
linear Lie group. If $f_i$ are the smooth factor maps above and
the subspaces $df_i(V_i)$ pairwise commute, then
$$
q\bigl(\prod_i A(V_i)\bigr)=A\bigl(\sum_i df_i(V_i)\bigr).
$$
Indeed the image of the product is generated by the individual
images, as seen by restricting to one coordinate at a time.
Naturality of the exponential identifies each image with
$A(df_i(V_i))$. Since their Lie algebra subspaces pairwise commute,
the exponential of a sum is the product of the exponentials, so
these subgroups generate the subgroup on the right.

For a reductive Levi, the center and the simple ideals of the derived
algebra form a direct sum with commuting summands. The differential
of the covering transports that decomposition to the covering Lie
algebra. Suppose that the factor differentials are injective, have
these transported images, and map their respective Cartan subalgebras
into the abelian Levi Cartan. Write a Levi Cartan vector as a sum of
factor vectors. Its bracket with the image of any one factor Cartan
vanishes. All terms from other factors vanish separately, so
injectivity implies that the corresponding factor vector centralizes
its Cartan. Since a Cartan subalgebra equals its normalizer, each
factor vector lies in its Cartan. The factor Cartan images therefore
sum to the Levi Cartan. Under the subgroup hypotheses of the
proposition, the product covering obtained from this decomposition
has the stated Cartan image and both subgroup inverse images.

For the positive inducing subgroup of a simple factor, let $Y$ be
its defining split Cartan vector and choose a base whose simple
roots are all positive on $Y$. Assume its tangent image is contained
in the sum of the factor Cartan and the root spaces of roots positive
on $Y$. A root positive on $Y$ is positive for the base because the
base-positive roots are sums of simple roots and the negative roots
evaluate negatively on $Y$. The inverse image of the Levi Borel Lie
algebra under the factor differential is a Lie subalgebra. If it
contains the factor Cartan and every positive simple root vector,
it contains all the positive root spaces by
[[node:root_data.split_cartan_lie_basis|generation by the simple root vectors]].
The connected positive inducing subgroup therefore maps into the
Levi Borel by the differential image criterion.

For the compact inclusion, suppose a smooth homomorphism from a
connected split simple factor intertwines the differentials of
the source and target Cartan involutions on the positive and
negative simple root vectors of normalized triples. The equalizer
of the two composed Lie algebra homomorphisms is a Lie subalgebra
containing those vectors. They generate the entire factor Lie
algebra, so the two differentials agree. Since the source is
connected, the corresponding smooth group homomorphisms agree.
The factor map thus sends the fixed subgroup into the target
fixed subgroup. A commuting square with the covering projections
gives the same containment for the inverse images of the fixed
subgroups under the projections.

For the original factor comparisons, let $p$ be a smooth
homomorphism from a connected split simple factor to the ambient
group. Suppose $p\circ q_i=r_{j(i)}$ for each simple root $i$ of
the factor, where $q_i$ and $r_{j(i)}$ are the prescribed real
rank-one homomorphisms and $j(i)$ is positive for the ambient
Borel. Differentiation gives $dp\circ dq_i=dr_{j(i)}$. Applied to the
diagonal matrices, this puts the simple coroots in the ambient
Cartan and hence puts the whole factor Cartan there. Applied to the
upper root matrices, it puts each positive simple root vector in
the ambient Borel Lie algebra.

The kernel of the factor Borel retraction to its discrete compact
Cartan is open, so its inclusion into the original factor has the
same differential image as the factor Borel. If the source and
target Borel Lie algebras have the indicated positive root
decompositions, the positive inducing criterion therefore sends
this connected kernel into the target Borel. The two normalized
rank-one families intertwine negative transpose with their Cartan
involutions. Thus the differential equality on the rank-one
homomorphisms gives the Cartan involution comparison on all simple
root vectors of the factor. It follows that $p$ intertwines the
Cartan involutions. A commuting square for a lift of $p$ transports
the inducing and compact inclusions to the subgroup inverse images
and transports the Cartan containment to the Lie subalgebra inverse
images under the vertical differentials.

For each simple factor, form the pullback of the original double
cover along its map into the ambient group. The connected component
of the identity in this pullback is open, since the pullback is
locally homeomorphic to the base factor. Its projection has open
image and that image is a subgroup of the connected base factor,
so the projection is surjective. Its kernel lies in the two-element
kernel of the pullback projection. Pulling back the base Lie atlas
along the restricted projection gives the Lie structure on this
connected source. The second projection has image in the original
covering Levi and is smooth by comparison with the projection to
the base Levi. Differentiating this square identifies its range
with the inverse image of the original simple ideal when the
base differential has that range and is injective.

The algebraic isogeny has central kernel on real points, and
postcomposition with the closed Levi inclusion preserves that
kernel. The finite compact Cartan contains the center of the
base simple factor, so both the base factor map and its lift have
finite kernels. Surjectivity of the restricted projection sends
the lifted center into the base center. Hence the lifted center is
finite and lies in the inverse image of the compact subgroup.

For a split pullback, a continuous section is an open embedding
because its composite with the covering projection is the identity.
Its image is a connected open subgroup and is closed as an open
subgroup, so it is the identity component. Thus the section
identifies the connected source with the ordinary simple factor
over the base. For a pullback equivalent to the prescribed
connected cover, the whole pullback is connected and the
equivalence identifies its identity component with that cover.

For a covering homomorphism of real Lie groups, the simply connected
positive inducing subgroup has a continuous section preserving the
identity. Its image is a connected subgroup. Division by the section
of the projected positive factor gives the factorization with the
full compact inverse image. If the covering homomorphism has finite
kernel and is a local diffeomorphism, its Lie algebra isomorphism
pulls back the base Cartan. Naturality of the exponential maps the
exponential subgroup of the lifted Cartan onto that of the base
Cartan. Centralizing the latter is equivalent to centralizing its
lift, since a commutator with a connected subgroup that lies in a
finite kernel is trivial.

Apply these statements to a family of commuting squares of factor
homomorphisms. Suppose the base differentials identify the factor Lie
algebras with the center and the simple ideals of the derived Levi,
the split central lift is injective and torsion-free, and the base
factor inducing and compact subgroups satisfy the stated containment
and centralizer identities. The lifted differentials have the
corresponding inverse-image ranges. Thus the lifted factor maps
commute and multiply to a finite central covering of the covering
Levi identity component, with exact inverse images of both the
inducing and compact subgroups. The exponential subgroup of the
lifted Levi Cartan is the image of the product of the exponential
subgroups of the lifted factor Cartans.

The chosen squares may be taken simultaneously from the connected
pullbacks of the original ambient cover. Use the second projection
of each pullback for the homomorphism to the covering Levi. For the
simply connected split center, the section of its restricted
covering has image the entire connected pullback and is inverse
to the projection. Thus torsion-freeness of this source and
injectivity of its lift follow from the corresponding properties on
the base. The product uses these projections and gives the exact
inducing and compact subgroup inverse images on the same cover.

For a base factor Borel, the inclusion of the kernel of its Cartan
retraction identifies that kernel homeomorphically with the positive
subgroup used in the product. Restrict the covering projection to the
inverse image of the Borel. The inverse image of the base compact
Cartan in this subgroup identifies with the intersection of the
lifted inducing and compact subgroups. The covering retraction
therefore takes values in this specific intersection and commutes
with projection. Its kernel is the embedded image of the simply
connected base kernel under the covering section, so it is simply
connected and locally path-connected. The joint assertion uses the
Lie structures pulled back by the same subgroup projections. It
gives the smooth inducing and compact factors, compactness of the
inverse image of the compact subgroup, and discreteness of the
inverse image of the compact Cartan.

For the entire family, take the positive subgroup at each index
to be the image of the corresponding retraction kernel. The
given smooth factorization on each base supplies its positive
factor in this image. The resulting product covering then has
the exact inducing and compact inverse images, and these same
factor subgroups have the smoothly lifted decompositions and
the Cartan retractions just described. Each retraction projects
to the prescribed original retraction and has simply connected
kernel.
