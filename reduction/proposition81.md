# Proposition 8.1

The counts and observations below refer to the compact experiment. Its final build record is available with the [2 December source checkpoint](../PROPOSITION81_CHECKPOINT.md).

The reference revision is c3863ce916cae85f3bc6f228628ff3afd87627e1. Counts are physical lines of Lean source, including new mathematical definitions, statements, proofs, comments and blank lines.

| Source | Reference | Compact edition | Net reduction |
| --- | ---: | ---: | ---: |
| Proposition 8.1 for arbitrary complex parameters (complete file) | 392 | 485 | -93 |
| The comparison at a dominant imaginary parameter (complete file) | 1,656 | 1,152 | 504 |
| Both principal files | 2,048 | 1,637 | 411 |
| Arbitrary parameter (theorem proof alone) | 139 | 236 | -97 |
| Dominant parameter (theorem proof alone) | 1,084 | 678 | 406 |
| Supporting files specific to Proposition 8.1, including both principal files | 33,721 | 16,113 | 17,608 |
| All ABPTV files imported transitively, including shared results | 168,425 | 148,160 | 20,265 |

The rows overlap. The proof of a principal theorem begins on the line containing its assignment and ends on its last nonblank line. The counts for a complete file include earlier lemmas. The last row includes work shared with other propositions.

For each revision, the supporting files specific to Proposition 8.1 are those imported by its two principal statements after removing the imports of the other numbered entries, the preserved algebraic and covering-group foundations, the spherical FPP, and the outstanding proof obligations. This gives 64 files in the current draft. The source inventories include all new mathematical files. [Counts and differences for individual files](verification/proposition-8-1/counts.json) · [Counting procedure](proposition81.py).

The fixed proof scope for this pass decreased from 32,229 to 16,113 physical lines, a reduction of 16,116 lines (50.005%). The count includes every surviving file in that scope and all new prerequisites specific to the proposition. Across the union of the original and compact import closures, including shared results, the editions differ by 20,396 lines. [Physical and transitive counts](verification/proposition-8-1/counts.json).

Lean accepted the revised Levi isogeny file, the finite-index summand theorem, and the selected constituent comparison in individual checks. The source comparison confirms the original written statements for all 122 numbered witnesses and the same 19 outstanding proof obligations. All 39 numbered definitions and abbreviations retain their complete declaration text after comments and whitespace are normalized. [Definition source audit](verification/proposition-8-1/numbered-definition-source.json). The 54 published spherical FPP files match the supplied archive byte for byte. The shared split-centre lemma now derives vanishing adjoint trace from the abelian Lie algebra of the real vector group. Lean checked its complete module separately. The covering diagnostic passed the split-centre inducing data and reached injectivity of the factor differentials. It then reported three inferred submodule-valued families where type-valued families were required. The corrected declarations passed a separate check. The linear check passed the corrected Cartan inclusion and reported a missing module structure in the differential-range statement. Lean accepted a separate argument supplying the module and Lie algebra structures explicitly. Both corrections have been installed. Ordinary full build 15 is checking the current sources. Before the shared lemma changed, 60 of the 64 proposition-specific files had compiled. Five of those earlier files depend on the revised shared lemma and are included in this rebuild. The two Levi equations, the dominant-parameter comparison, and Proposition 8.1 still require complete verification.

As of 2 December 2026, ordinary full verification 15 has supplied current compiled outputs for 59 of the 64 proposition-specific modules. The remaining five are the normalization file, the covering and linear Levi equations, the dominant-parameter comparison, and Proposition 8.1. The full verification remains active. [Saved progress and resumption instructions](../PROPOSITION81_CHECKPOINT.md).

## Withdrawn files from the 103-file inventory

The compact draft has removed **56 of the 103 files**. They contained **10,623 physical lines** at the inventory date. The fixed proof reduction above measures the net decrease after incorporating the necessary arguments in surviving files.

The compact Cartan endpoint argument replaces LeviPiProductCompactType. The common compact extension theorem and the common normalization of inducing actions replace LeviProductCompactRotations and LeviSphericalProductCoefficients. Proposition 8.1 takes both normalized induction comparisons as hypotheses, so the independent construction in NormalizedParabolicInducingAction can be retired. The original compact differential comparison for Harish-Chandra modules remains in the compact edition. [Original proofs of superseded assertions](verification/proposition-8-1/superseded-in-proof.json) · [Independent supplementary proofs](verification/proposition-8-1/supplementary-results.json).

The finite-index selection already supplies an equivariant projection onto a joint summand and an equivalence from the selected tensor constituent. Applying the finite-index criterion to those maps gives the comparison without constructing new actions on the image of the embedding. This removes LeviTensorUnitarity as well as the earlier specialized LeviDistinguishedProductUnitarity. The same pullback covering supplies the full and connected Levi factor projections, so the separate LeviFactorLiftGeometry file falls outside the retained proof. The finite-family rotation argument retains the projections used in (8.2)(b). The binary spectral theorem used in Section 12 remains in the edition.

The cocharacter conjugation curve of a Borel point specializes within the Borel because its nonzero values factor through that closed subgroup. The finite Cartan value is constant along the real curve, so specialization retracts the positive inducing kernel onto its intersection with the Levi. This replaces the separate real parabolic retraction and kernel-containment constructions.

<details>
<summary>All 56 files</summary>

#### Distinguished constituents and forms on the Levi product

| Withdrawn file | Lines at the 103-file inventory |
| --- | ---: |
| LeviProductSelectedUnitarity.lean | 408 |
| LeviProductCartanSelection.lean | 319 |
| NormalizedInducingProduct.lean | 315 |
| LeviProductCompactRotations.lean | 261 |
| LeviNormalizedProductUnitarity.lean | 240 |
| LeviSelectedInducingUnitarity.lean | 232 |
| CoinducedPiProductSmooth.lean | 207 |
| LeviCompactExtensionUnitarity.lean | 181 |
| CoinducedProduct.lean | 173 |
| LeviPiProductCompactType.lean | 169 |
| LeviSphericalProductUnitarity.lean | 168 |
| LeviTensorUnitarity.lean | 162 |
| OriginalLeviCoverInducingRestriction.lean | 153 |
| CoinducedPiProductDifferential.lean | 144 |
| LeviSphericalProductTraces.lean | 136 |
| LeviDistinguishedProductUnitarity.lean | 136 |
| LeviProductCompactType.lean | 116 |
| CoinducedPiProductDistinguished.lean | 87 |
| LeviPiProductCompactSpectrum.lean | 83 |
| OriginalLeviDistinguishedComparison.lean | 79 |
| LeviSphericalProductCoefficients.lean | 72 |
| LeviPiTensorProductUnitarity.lean | 64 |

#### Subgroup and logarithm calculations for the Levi product

| Withdrawn file | Lines at the 103-file inventory |
| --- | ---: |
| LeviFactorCentralIsogeny.lean | 411 |
| LeviSplitCenterProductSubgroups.lean | 388 |
| OriginalLeviInducingData.lean | 249 |
| OriginalLeviBorelTrace.lean | 214 |
| LeviProductBorelFactors.lean | 186 |
| LeviCompactFactorImage.lean | 174 |
| LeviInducingRestriction.lean | 166 |
| OriginalLeviDynkinComponent.lean | 153 |
| LeviPositiveFactorImage.lean | 140 |
| OriginalLeviBorelLieStructure.lean | 138 |
| LeviFactorIdentityComponent.lean | 114 |
| LeviInducingKernelRestriction.lean | 108 |
| LeviProductFactorTransport.lean | 102 |
| LeviProductTangent.lean | 99 |
| LeviFactorSimpleRoots.lean | 98 |
| LeviCompactFactorization.lean | 93 |
| OriginalLeviBorelPositiveRoots.lean | 83 |
| OriginalLeviCartanLogarithm.lean | 60 |
| LeviBorelKernelDifferential.lean | 59 |

#### Assembly of the equations on both Levis

| Withdrawn file | Lines at the 103-file inventory |
| --- | ---: |
| OriginalLeviFullFactorUnitarity.lean | 825 |
| OriginalLeviFactorConstituentUnitarity.lean | 548 |
| OriginalLinearLeviEquation83b.lean | 336 |
| OriginalLinearLeviFullFactorUnitarity.lean | 333 |
| OriginalLinearLeviProductUnitarity.lean | 268 |

#### Closed subgroups and induction for the standard Levi

| Withdrawn file | Lines at the 103-file inventory |
| --- | ---: |
| OriginalParabolicLeviRetractions.lean | 227 |
| ParabolicCompactOrthogonalSplit.lean | 219 |
| ParabolicCompactDifferential.lean | 166 |
| NormalizedParabolicInducingAction.lean | 165 |
| OriginalParabolicKernelInBorel.lean | 152 |
| ParabolicCartanTraceComparison.lean | 129 |
| ParabolicCartanRootTrace.lean | 97 |
| ImaginaryParameterWeylSeparation.lean | 89 |
| ImaginaryLeviMaximalTorus.lean | 67 |
| LeviSubgroupLieStructure.lean | 62 |

</details>

## Mathematical reductions

The general comparison of double covers applies directly to the pullback to each simple Levi factor. The return condition on a simple rotation is preserved by pullback. A nonclosed lift joins the two kernel points, and in a connected cover the root-length formula detects a nonclosed simple rotation. The same formula detects a nonclosed lift in a connected difference cover. This gives the required equivalence or section without a separate simple-rotation classification file.

The scalar Weyl comparison uses the existing rank-one integral intertwiner at the odd parameters and the original spherical principal series already specified by Proposition 8.1. The hypothesis that the logarithm vanishes on the finite Cartan supplies the required restriction. On the covering side the same lift to the identity component of the pullback transports both the normalized rotations and their compact Cartan endpoints. Both auxiliary files have been withdrawn.

The corresponding exponential line gives the stabilizer of a centralizing tangent vector in the adjoint action. Its regular adjoint coefficients vanish on the original immersed subgroup and hence on the real points of its algebraic closure. The compact-type level in Proposition 8.1 uses the equality of the compatible real scalar action with restriction of complex scalars. This removes the separate scalar restriction file.

On a split simple factor, the selected Cartan coefficient extends by composition with the projection onto the kernel of the cover, defined using the section. A single change of coefficients identifies both the inducing and compact types with the scalar sign types. The identity-component criterion then compares the selected constituents directly. This removes two separate spherical comparisons and the subsequent transport of the sign type to the selected coefficient space.

The general lifted-rotation comparison now matches every factor rotation to an ambient rotation, up to reversal. The proof applies the ambient level estimate and no longer needs to prove that the matched root lies in the vanishing-coroot subset. The separate rotation comparison file contained 112 lines before withdrawal and was outside the 103-file inventory.

The pullback projection and the predicate specifying the full compact type are now stated with genuine-series transport and the data for (8.2)(b), respectively. These are the two declarations that still occupied the separate constituent file. A factor rotation maps to an ambient compact rotation, possibly with its parameter negated. The same comparison gives the level bound on the product compact group after composition with the ambient inclusion. The covering-side proof therefore uses the originally specified rotations throughout. The independent assertion that each retained ambient rotation belongs to the Levi is recorded with its reference proof.

Naturality of the one-parameter subgroups shows that the Borel coordinate differentials are jointly injective. The bracket with a vector from one factor therefore equals the coordinate projection followed by that factor’s adjoint action and inclusion. Cyclicity of trace and the retraction identity give the positive-root sum comparison for both Levi equations. This removes LeviProductTangent and the separate construction of the product Lie algebra equivalence.

In (8.2)(b), separate the chosen compact tensor factor. The rotation is the identity on the complementary tensor product. Taking coordinates in a basis of that product and differentiating the resulting equivariance shows that every eigenvalue occurs in the chosen factor. This removes the separate finite-product spectrum file. For the matrix restriction to the eigenspace of a central vector, the formula for the matrix of a composition gives the two matrix identities from the corresponding identities of linear maps.

The diagonal generator of the normalized rank-one homomorphism maps to the coroot. The formula for the simple reflection in inducing coordinates therefore gives the parameter in the genuine and spherical reflection theorems directly. Equality of the scalar and spherical complementary series gives the reflection invariance for the specified linear compact type. This removes the 294-line Weyl comparison file from the full proof, with a net saving of 263 lines. This file was outside the original 103-file inventory.

The centralizer in the Borel is the inverse image of the ambient centralizer under the Borel inclusion. Its image is therefore the intersection of the Borel and the Levi. The normalized endpoints generate the finite Cartan of the base by applying the covering projection directly to the generating family upstairs. The split factor projection on the identity component is the inverse of the equivalence defined by the section. Its injectivity and the transport of its inducing series follow from this same identity.

The two Levi equations use the same normalized inducing data on the split central factor. Its logarithm is the identity in additive coordinates. The Borel subgroup and the kernel of its trivial retraction are both homeomorphic to the central vector group. The Lie equivalence between the two Levi realizations identifies the simple ideals by an order isomorphism. The kernel of Levi multiplication injects into the product of the simple centres because an element trivial on those coordinates belongs to the split central factor, where multiplication is injective.

On a nonsplit factor both selected compact extensions are constructed on its full connected pullback, using a single restriction of the ambient compact type. On a split factor the compact extension on the identity component is the trivial representation. The original split torus lies in the Levi and remains geometrically maximal there by restriction. This argument now appears directly in the proof that the Borel meets every component of the real Levi. The separate constructions of compact extensions that have no remaining uses are recorded in the reference edition.

The adjoint endomorphism of the Borel Lie algebra is conjugate to the restriction of the ambient adjoint endomorphism to its image. The trace formula for a direct sum of invariant subspaces applies to that image. The nonzero root spaces have dimension one, so the logarithmic root sum and the adjoint trace agree on the Cartan subalgebra. Their difference vanishes on brackets and therefore on each root summand. This gives one proof of the Borel trace comparison. The two Levi equations use the same parabolic retraction to prove simple connectedness and local path connectedness of the inducing kernel. The Levi constructions also use the existing real-point group and Lie structures directly.

The embedded Lie structures on the Borel and compact intersections with the Levi now follow from the same theorem on the real-point image of a closed immersion. The adjoint action of a Weyl representative preserves the Killing form. If it preserves the imaginary part of the parameter, it fixes the dual Cartan element and centralizes the corresponding exponential line. These arguments replace two files from the original inventory. The remaining files from the original inventory are in the import closure of the proposition.

Both Levi comparisons use the original Borel realizations of the simple factors. The covering realization supplies its normalized rotations and algebraic roots. The Borel realization supplies the rank-one data in the linear argument. The final Weyl argument applies directly to the covering complementary series and the inverse image of the linear complementary series. The proof of Proposition 8.1 now includes that argument, replacing three intermediate statements.

The retained simple roots identify the Dynkin components with the simple ideals of the derived Levi. The base of each ideal follows from the same coroot-span criterion as the base of the centralizer. The algebraic inclusion identifies the kernel of each factor map with that of its central isogeny. The computed differential identifies each prescribed rank-one homomorphism by connectedness of the real special linear group. The closure argument uses smoothness of the algebraic inclusion and the existing bracket criterion for exponential lines.

The compact and inducing actions on the tensor product restrict to the same Cartan action. The original tensor space therefore carries both actions, and the two intertwiners have the same underlying map. Irreducibility of the compact type follows from irreducibility of its finite Cartan restriction. The derivative of the positive inducing kernel inclusion factors through the Borel derivative. Evaluation of the complexified tensor action on real vectors now gives the required real unitarity criterion directly.

A smooth vector character has zero differential on brackets because its target is abelian. This gives the comparison of the Borel logarithms and the logarithmic formula for the adjoint trace through the Cartan and positive root subspaces of the Borel Lie algebra. The two Levi equations return the coroot coordinates and unitarity comparisons used by Proposition 8.1. The independent direct-sum identification and the repeated linear criterion with an explicitly restricted compact character are recorded in the reference edition. The factor proof uses the split and nonsplit alternatives supplied by rank-one monodromy.

The two Levi equations now use the same restriction of inducing data to the exponential centralizer. A single lift to the split torus gives the centralizer's smoothness, the formula for the Borel intersection, and inversion by the Cartan involution. In each Borel realization the Cartan subalgebra is identified directly as the image of the prescribed torus differential.

The algebraic factor map carries the real points of the factor split torus into the ambient split torus. Naturality gives the same inclusion for the factor exponential subgroup. Commutativity of the ambient torus then gives both centralizer relations used in the isogeny proof. The separate binary unitarity criterion and two unused consequences of the product construction are recorded in the reference edition.

The comparison in (8.4) applies the two induction equivalences to the retractions supplied by the algebraic Levi conclusions. On a nonsplit factor the cover equivalence transports the selected compact type to the prescribed cover. Uniqueness of lifts identifies its rotations, and the real-parameter correspondence applies there. For the comparison of two genuine types on the same pullback, the same compact Cartan conjugation transports both the rotations and the principal series.

The comparison on the fixed Levi product uses an irreducible tensor summand of the pulled-back finite Cartan representation. The same multiplication identity identifies the inducing subgroup, the compact subgroup, and their intersection on each factor. Connectedness of the product of the retraction kernels gives the compatibility of the retractions. The normalized inducing actions and the compact extensions then give the unitarizability comparison.

The proof of (8.2)(b) applies the product calculation to the simple factors constructed in the algebraic argument. The maps of their split tori identify the inducing and compact subgroups with the required inverse images directly. The two intermediate assertions with independently prescribed factor data are recorded in the reference register.

The differentiated comparison of principal series uses the chain rule for right translation under the composite of the finite covering and the open inclusion. The logarithm comparison restricts the differential to the Cartan once. The same restriction gives its values on simple coroots and identifies the vector characters on the entire Borel.

The linear Levi Borel has differential image equal to the intersection of the ambient Borel and Levi images. Its Cartan gives surjectivity of the restricted logarithmic differential. The retained positive root spaces give its adjoint trace. Both equations use this calculation, and the covering calculation transports the trace by the covering differential. The canonical real-point equivalence also transports the isogenies and their differential ranges directly to the real Levi.

The ambient Borel and compact factors restrict to the embedded subgroups in the Levi. The finite Cartan isomorphism transports the retraction and shows that the parabolic projection sends the ambient inducing kernel into the Levi inducing kernel. The resulting retract gives simple connectedness, and openness gives local path connectedness. The general covering construction then gives the inducing data for the Levi cover and for the full and connected factor pullbacks.

Multiplication of the factor exponentials is the exponential of the sum of their differential images. This identity identifies multiplication in exponential coordinates and computes the image of the factor Cartans. The rank-one comparison then uses the algebraic split-torus factorization and the subgroup inverse-image theorem directly.

The positive and compact subgroup comparisons use the actual connected real simple factor. The simple root vectors generate its Lie algebra, so compatibility on these vectors identifies the differentials of the two composites with the Cartan involutions. Uniqueness of integration gives equality on the group. The positive vector and Cartan inclusions give the inclusion of the connected positive kernel.

The prescribed rank-one homomorphism lifts along the injective Levi differential. Its factorization through the derived Levi follows from perfection of $\mathfrak{sl}_2(\mathbb R)$. Both the coroot and root-space comparisons use this lift. On the group side, the prescribed compact rotations pass directly to the connected pullback by the inverse cover equivalence in the nonsplit case and by the section in the split case.

The pullback classification applies the simple-root monodromy criterion to the rank-one maps of the actual Levi factor. Its two conclusions supply the prescribed cover equivalence and the section. The separate comparison of metaplectic simple roots is recorded in the reference register.

For the selected constituents in (8.2)(b), the full pullback and its identity component use restrictions of one logarithm on the base Borel. One endpoint calculation excludes the eigenvalue $-1$ in the ambient compact type. In the split case the spherical constituent of the base gives the test for both the full and the connected constituent. The finite Cartan decomposition uses the general external tensor theorem for its first factor.

The retained product argument uses the finite family of inducing coefficients and the corresponding trace restrictions. Its earlier binary normalization, the separate parabolic complement trace, and the separate product compact occurrence are recorded in the reference register. These three files had already left the fixed proof scope when their remaining publication imports were removed.

Pointwise tensor evaluation takes values in the prescribed product coefficient space. On the finite-dimensional subspaces supporting a tensor, the scalar evaluations span the duals. Their products therefore detect the tensor by finite-dimensional duality. The complex coordinate projections are obtained from the real projections by scalar extension, which preserves surjectivity and commutes with a finite product. A tensor of finite-dimensional invariant subspaces gives compact finiteness. Applying the manifold chain rule to the coordinate functions and then differentiating the multilinear map gives the infinitesimal action on the tensor. The algebraic tensor-subquotient theorem now applies directly to this embedding.

The split centre and the simple factors first multiply into the linear Levi. Its finite central covering of the identity component gives the Borel and compact inverse images. On the double cover, the connected pullbacks map into the covering Levi by their second projections. Their images commute by the finite-kernel centralizer identity, and their multiplication is a local homeomorphism by the commutative square with linear multiplication. Its image is the identity component. Finiteness of its kernel follows from finiteness of the base multiplication kernel and the factor projection kernels. The same square gives both subgroup inverse images.

For both comparisons the positive subgroup of a factor is the image of the kernel of its finite Cartan retraction. The normalized inducing factorization gives the product of this subgroup and the compact subgroup. The common multiplication proof makes this construction for all factors. The differential of the split central coordinate is injective with central image, so its domain has zero bracket and its image lies in every Levi Cartan.

The section over the simply connected Borel retraction kernel supplies the lifted retraction and the smooth factorization used in the normalized principal series.

The retained Dynkin base is transported to the derived Levi once. Its components give the simple ideal indices directly, and the comparison of based split simple Lie algebras gives the isogeny differential with the prescribed ideal as its range. One differentiation of the simple rank-one identities supplies the coroots and the Cartan map for both Levi equations, as well as the root-space comparisons for conjugation by the compact Cartan.

The algebraic factor maps are constructed in the indexed comparison from the isogenies onto the derived ideal closures. One split torus in the Levi contains the central tangent directions for all the derived ideal closures. The spectral projection onto a nonzero eigenspace of a central tangent matrix gives a determinant character on its centralizer. Its differential is the trace after projection. That trace vanishes on brackets and has nonzero value in the chosen central direction, excluding that direction from the tangent algebra of the closure. The principal proof uses the resulting central kernel and the rank-one maps. The separate identity-component and pullback comparisons are recorded in the reference register.

The imaginary part of the parameter determines a standard Levi. For each simple factor on which the restricted cover splits, the coroot multipliers are all one. On a factor with connected double cover, the prescribed correspondence identifies the multiplier with that in the two original pairing and coroot formulas. Pointwise equality of the two multipliers therefore transports both formulas. The identity on the split centre and equivalence of the index sets of simple factors give the comparison in (8.4). The proof uses the two stated induction equivalences and the original real-parameter hypothesis.

The group isomorphism between the inverse image of a subgroup in the Levi and the ambient intersection transports the Borel and compact charts. When both Lie structures are prescribed, the same isomorphism is smooth by automatic smoothness and compares the images of the two differentials. This removes LeviSubgroupLieStructure.

The canonical isomorphism between the ambient intersection $B\cap K$ and the inverse image of $B$ in $K$ identifies the restrictions of the logarithm and inducing representation. The same isomorphism transports irreducibility. Restricting the Borel and compact factors to the Levi is a single group-theoretic argument for both choices of smooth charts. The finite family of inducing data is specified on its central coordinate and on each simple factor. Finally, the stabilizer of the complementary series contains the simple reflections and hence the Weyl group.

For the covering product, two equivariant lifts with the same evaluation at the identity agree on the compact subgroup by right equivariance, and they agree on the whole product by inducing equivariance. This identifies the chosen summand for the finite-index comparison. In (8.3)(b), the identity covering of the linear Levi gives the product of the split centre and the prescribed connected algebraic groups directly. The fixed-product criterion then applies to their normalized spherical series.

The finite-product construction of normalized inducing data uses the basic principal series. The orthogonal splitting of compact parabolic directions uses its own differential and complement results. Both complete files passed with their direct imports, and the former auxiliary theories remain available in the edition. [Complete module checks](verification/proposition-8-1/direct-imports.json).

The stronger Borel factorization supplies the original finite Cartan projection, split logarithm and smooth global factors, together with the topology of the kernel. Forgetting the extra witnesses yields the original weaker statement. The factorization file decreases from 361 to 205 lines. The same projection from the stronger inducing-factor statement reduces its file from 169 to 136 lines. Lean checked both implications against their original hypotheses and conclusions. [Original statements and implication checks](verification/proposition-8-1/borel-factor-corollaries.json).

The bracket identity for a finite-dimensional representation now uses the preceding realization of its actual differential in finite coordinates. The real and complex bracket identities and the coordinate realization passed together. All three complete public statements and their transitive axioms agree exactly in the two editions. [Compiled finite differential statements](verification/proposition-8-1/finite-differential-statements/comparison.json). [Complete finite-differential verification](verification/proposition-8-1/finite-differential-bracket.json).

The differential of the determinant at the identity is the trace over both $\mathbb R$ and $\mathbb C$. Multilinearity in the rows reduces the derivative to the sum of the diagonal entries. This one proof supplies the two coordinate formulas and their restrictions. All 37 original public declarations, including the cofactor chart, have identical elaborated types, definitions and transitive axioms. [Comparison of the determinant declarations](verification/proposition-8-1/determinant-statements/comparison.json).

For the two pseudospherical intertwining identities at positive odd parameters, put $s=2n+1$ in the corresponding identities for all real $s>0$. Then $s-1=2n$ and the real sine power agrees with its integral power. The two original proof bodies of 83 and 124 lines now have five lines each. The full module decreases from 515 lines at the reference revision to 306 lines. Lean checked the real-parameter proofs and the specialized intertwining identities. [Complete intertwining proofs](verification/proposition-8-1/odd-parameter-specializations.json).

Lean also checked the stronger Borel factorizations and their two projected corollaries in full. The compact occurrence theorem for a finite product of Levi factors uses the restriction of the rotation spectrum and extension from the finite Cartan. Its proof now imports these results directly. This removes the 116-line binary occurrence file from its prerequisites. The binary theorem remains available separately. [Complete mathematical checks](verification/proposition-8-1/borel-complete-proofs.json).

In the geometric zero-weight criterion, fix a toral tangent vector $v$. If both $X$ and $d\theta(X)$ lie in $\ker\operatorname{ad}(dj(v))$, their half-sum and half-difference lie there by linearity. This proves the commutation assertions for both Cartan eigenspaces. [Complete verification of the zero-weight criterion](verification/proposition-8-1/zero-weight-eigenspaces.json).

The isomorphism of the derived Lie algebras identifies both the simple ideals and the trivial solvable radicals. The real-point range comparison gives the same ambient differential image. The rank-one differential of each factor isogeny gives both the group homomorphism identity, by connectedness, and the comparisons of coroots and subgroup images.

The Levi differential intertwines the shifted adjoint operators and all their powers. This gives the generalized weight-space comparison and transfers triangularizability to the Levi through the invariant image of the differential. Each factor isogeny differential is an isomorphism onto its prescribed simple ideal followed by the ideal inclusions. The range and injectivity follow from this one composition.

## Supplementary Section 8 results

Beyond the proof of Proposition 8.1, the original Section 8 exposition cited separate constructions of parabolic induction on compactly realized functions. The two induction equivalences are already hypotheses of the proposition. The compact edition withdraws 61 independent files, amounting to 9,250 lines at the reference revision, and 61 import lines. They supplied conditional Haar-form, differentiated parabolic-induction, binary tensor comparisons, a standalone pullback classification, and separate exponential and normalized product comparisons. The draft supplies the trace argument directly to the spherical product comparison. The separate comparisons of normalized principal series through the finite Cartan isomorphism are recorded with the original proofs. The retained argument uses the induction equivalences in (8.2)(a) and (8.3)(a) as hypotheses. It also retires specialized results in the proof files whose declarations have no remaining callers. [Independent supplementary proofs](verification/proposition-8-1/supplementary-results.json) · [Original specializations in the proof files](verification/proposition-8-1/superseded-in-proof.json).
Four of these supplementary files treat contraction of the real points of the specialization kernel, differentiation of the half-modular Haar character on a parabolic cover, and evaluation of linear or sesquilinear forms along compact exponential curves. The algebraic specialization kernel and the basic covering groups remain in the compact edition. [Register of withdrawn assertions](verification/proposition-8-1/supplementary-results.json).


Including the supporting files used in its proof, the draft Section 8 reduction is **26,247 Lean lines** from the reference revision. For the independent withdrawals, the experimental files contained 9,150 lines immediately before their respective withdrawals.

Including the full supporting library, the independent withdrawals, and their umbrella imports gives 28,163 fewer physical lines across the material associated with Section 8. This wider count includes work shared with other sections.

## Written exposition

Across the Section 8 paper entry and all 19 supporting mathematical entries, the exposition decreased from 10,319 to 4,229 physical lines, a reduction of 6,090 lines and 44,016 whitespace-delimited words. The paper entry follows (8.2)–(8.4). The group-centralizer entry proves the finite product of commuting exponential subgroups once and uses the same stabilizer argument for both parameter comparisons. The accompanying pages prove the finite tensor criterion once, derive the parabolic and covering trace identities from the same weight-space calculation, and construct the exponential coordinates and connected Hopf grading of the specialization kernel over arbitrary real algebras. One weight calculation now gives the radical, Levi and parabolic differential images. A single criterion for factorization of an exponential curve through a closed subgroup also gives the three root-group tests. The same differential images prove dominance of opposite multiplication, identify the regular centralizer with the original torus, and recover the standard Levi and parabolic by their root groups. A left-invariant density gives the Haar scaling law and the Levi modular character on the inducing Cartan. The Cartan decomposition of the imaginary-parameter Levi and the transport of its reflections now use one root-space argument. A determinant character separates each central tangent direction from the derived ideal, allowing one construction of all its algebraic simple factors. Evaluation at the identity gives the normalized induction-in-stages map and, after differentiation, its compatibility with the Levi action. Compact covariance reconstructs the Lie action from this evaluation and reduces its bracket identity to one spanning argument. The original proofs of the supplementary assertions are linked from the relevant entries. [Per-document counts](verification/proposition-8-1/documents.json).

The numbered paper entry decreases from 10,988 to 679 words. All 362 declarations originally cited there can be located in the compact exposition or the reference register. For the specialization kernel, testing a polynomial at a sum of square-zero variables recovers each coefficient. This gives the exponential coordinates over every commutative real algebra. Polynomial conjugation then gives both geometric connectedness and the connected grading of its coordinate Hopf algebra.

The two section catalogues now point to the conditional proof and its induction hypotheses. The active catalogue links all 19 supporting entries. Including both catalogues, the 22 documents decreased from 10,348 to 4,252 lines, and from 77,297 to 33,048 words. The net reduction across all 22 documents is 6,096 lines and 44,249 words. [Catalogue links and counts](verification/proposition-8-1/catalogues.json).

The design ledger has 40 decisions explicitly headed Proposition 8.1 and 24 further entries on the Levi, its coverings, and the constituent comparisons. Together these entries decreased from 4,124 to 1,751 lines. They retain all 398 distinct cited declarations and expressions. Across the exposition, catalogues, and these ledger entries, the total decreased from **14,472 to 6,003 lines** and from 108,706 to 45,988 words. This removes **8,469 lines and 62,718 words** of writing. [Entry-by-entry measurement](verification/proposition-8-1/ledger.json) · [Verification of the design ledger](verification/proposition-8-1/ledger-checks.json).

In the tensor-product exposition a single formula compares the normalized inducing characters for every finite family of Levi factors. Applying the adjoint trace to one coordinate proves the required restriction of the positive-root half-sum. A single compact rotation argument on the external tensor gives the spectral bound and establishes the precise endpoint $r(\pi)$ used for extension from the finite Cartan. [Tensor products and the finite Cartan](../docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/08_real_parameters/tensor_product_irreducibility.md).

<details>
<summary>Line and word reductions for the paper entry and all supporting mathematical pages</summary>

| Mathematical page | Reference lines | Compact lines | Lines removed | Words removed |
| --- | ---: | ---: | ---: | ---: |
| [Section 8 of the paper](../docs/knowledge/paper/08.md) | 276 | 25 | 251 | 10,309 |
| [Cocharacter Conjugation on the Weight Filtration](../docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/08_real_parameters/cocharacter_conjugation.md) | 2,012 | 693 | 1,319 | 7,096 |
| [The Haar Pairing in Compact Induction](../docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/08_real_parameters/compact_induction_haar_pairing.md) | 1,040 | 276 | 764 | 4,298 |
| [The Cartan Decomposition for the Imaginary-Parameter Levi](../docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/08_real_parameters/imaginary_levi_cartan.md) | 1,335 | 584 | 751 | 4,517 |
| [Irreducibility of External Tensor Products](../docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/08_real_parameters/tensor_product_irreducibility.md) | 996 | 422 | 574 | 3,256 |
| [Reduction of the Unitary Shimura Correspondence to Real Parameters](../docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/08_real_parameters/complex_parameter_reduction.md) | 591 | 134 | 457 | 3,527 |
| [The Group Centralizer of the Imaginary Parameter](../docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/08_real_parameters/imaginary_parameter_group_centralizer.md) | 1,000 | 477 | 523 | 3,148 |
| [The Normalizing Character in Induction in Stages](../docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/08_real_parameters/normalized_induction_stages.md) | 556 | 243 | 313 | 1,902 |
| [Differentiation in the Compact Realization of Parabolic Induction](../docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/08_real_parameters/parabolic_compact_differential.md) | 449 | 195 | 254 | 1,297 |
| [Unitarizability of External Tensor Products](../docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/08_real_parameters/tensor_product_unitarity.md) | 466 | 208 | 258 | 1,426 |
| [The Normalized Inducing Action from a Levi Subgroup](../docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/08_real_parameters/normalized_parabolic_inducing_action.md) | 291 | 152 | 139 | 728 |
| [The Algebraic Subgroup of the Imaginary-Parameter Centralizer](../docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/08_real_parameters/algebraic_imaginary_centralizer.md) | 209 | 104 | 105 | 601 |
| [Invariant Pairing of Quotients Generated by a Compact Type](../docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/08_real_parameters/distinguished_paired_quotients.md) | 187 | 86 | 101 | 658 |
| [The Adjoint Involution and Infinitesimal Characters](../docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/08_real_parameters/enveloping_hermitian_adjoint.md) | 320 | 242 | 78 | 316 |
| [Unitarity of the Split Central Character](../docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/08_real_parameters/split_central_character_unitarity.md) | 137 | 83 | 54 | 131 |
| [The Imaginary-Parameter Centralizer and Its Roots](../docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/08_real_parameters/imaginary_parameter_centralizer.md) | 133 | 78 | 55 | 235 |
| [Exactness in the Compact Realization of Parabolic Induction](../docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/08_real_parameters/compact_coinduction_exactness.md) | 123 | 80 | 43 | 236 |
| [The Borel Factorization of the Real Imaginary-Parameter Levi](../docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/08_real_parameters/imaginary_levi_components.md) | 95 | 64 | 31 | 200 |
| [The image of an induced map on smooth compact-finite functions](../docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/08_real_parameters/compact_coinduction_image.md) | 45 | 34 | 11 | 70 |
| [Transitivity on Equivariant Functions](../docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/08_real_parameters/coinduced_transitivity.md) | 58 | 49 | 9 | 65 |

</details>

## Verification

All 122 named witnesses of the 61 numbered entries have their original written statements. The reference counts 56 entries as complete at their stated scope, three as paper inputs, and two as conjectures. Of the 570 statements in the original catalogue, 356 retain their original stand-alone written statements. The coordinate projection lemmas now state their common hypotheses once. The Lean types of the two surjectivity statements agree with the earlier compiled types up to binder names. [Comparison of the complexified projection](verification/proposition-8-1/section-variable-comparisons.json). The registers contain 32 independently withdrawn and 181 superseded auxiliary statements. All 19 original proof obligations retain their status. All 54 spherical FPP sources match the supplied archive byte for byte. [Statement comparisons](current/source-preservation.json) · [Spherical FPP source comparison](verification/fpp-example/protected-sources.json).

Lean accepted all five archived spherical FPP files outside the default target, including the split linear theorem. [Separate Lean checks](verification/fpp-example/standalone-lean-checks.json).

The independent Lean exports agree for all 37 declarations in the first joint comparison, including their types and transitive axioms. [Elaborated declarations](verification/proposition-8-1/checked-joint-imports/comparison.json).

At the preceding documentation check, all 20 revised mathematical pages rendered with their formal references. The documentation check found 0 errors and 133 warnings. The reverse-reference check found 0 mismatches, and all 112 repository tests passed. [Documentation checks](verification/proposition-8-1/documentation-checks.json).

At that checkpoint, KaTeX 0.16.46 accepted all 3,209 mathematical expressions across the 20 pages. [Formula counts and source identities](verification/proposition-8-1/formula-rendering.json).
A separate comparison verified the full types and defining expressions of 11 declarations involving the original differentiability witnesses. [Types and defining expressions](verification/proposition-8-1/implicit-witnesses/comparison.json).

The enlarged comparison established exact agreement of types, definitions and transitive axioms for all 136 declarations across 66 jointly imported modules. It includes the original definitions of the fine and petite compact types. [Compiled declarations and axiom comparison](verification/proposition-8-1/checked-original-witnesses-136/comparison.json).

In five further supporting modules, all twelve examined declarations have their original complete types and defining expressions. [Five supporting modules](verification/proposition-8-1/further-implicit-witnesses/comparison.json).

The three original pseudospherical intertwiner statements are definitionally equal to their compact counterparts. This comparison unfolds the original proofs of the differentiability bound and of the required order of smoothness on $\mathrm{SL}_2(\mathbb R)$. Their universe parameters and transitive axioms agree. [Kernel verification of the three intertwiner types](verification/proposition-8-1/odd-parameter-statements/statement-equality.json).

The comparisons cited above apply to earlier revisions. The first full build began after the reduction exceeded 50 percent. The current draft also uses one Lie algebra lemma for the second and third adjoint actions of the normalized compact root generator in both Weyl reflection proofs. The full build accepted both revised Weyl reflection files. The shortened Levi covering product also compiled during the ordinary build. Individual checks accepted the genuine-series transport and the declarations specifying (8.2)(b). The previous ordinary build exhausted Lean’s reduction allowance in the algebraic Levi proofs of (8.2)(b) and (8.3)(b). Lean separately accepted the connected Levi rotation argument. The revised linear proof uses explicit cases for the Cartan inclusion and range of each factor differential. The covering proof exhausted the higher heartbeat limit in full build 13. The current version separates the connected rotation calculation and the factor unitarity argument into auxiliary lemmas. It abstracts the two subgroups and their dependent data together before applying the subgroup equalities. Lean accepted this transport in the original mathematical context in a separate check. The linear proof supplies the group structures explicitly for the factor homomorphisms and the kernels of the retractions. It also supplies the Lie algebra structures for the exponential subgroup in the compact Cartan comparison. The split-centre inducing-data lemma now proves the adjoint trace condition using the abelian Lie algebra of the vector group. The factor model families in the covering proof are explicitly type-valued, and the linear differential range supplies its module structure explicitly. Full build 15 is checking these changes. The compiled comparison of the two principal statements and their transitive axioms follows a successful build.

All 58 modules listed as retained foundations are present. Fifteen already lay outside the default target of the reference edition. Focused Lean checks accepted all fifteen on their current sources, including the rational endpoint bundle and the three geometric Cartan or compact image constructions. [Named foundations](retained-foundations.json) · [Covering-group comparisons](verification/proposition-8-1/retained-covering-images.json).
