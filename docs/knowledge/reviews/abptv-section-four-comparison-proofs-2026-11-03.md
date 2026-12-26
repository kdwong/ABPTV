# Section 4: the three comparison proofs

Date: 2026-11-03.

The objective remains to finish all Section 4 proofs. The preceding rearrangement was progress: it separated the construction statements from the proved conditional period and spectral results. The present contribution supplies written proofs of Comparisons A1.1–A1.3 and verifies the coroot-identification argument in Lean. It does not complete the original algebraic construction theorems.

## Mathematical content

Comparison A1.1 now includes the reductive Cartan convention and a proof on the original real-point groups. A faithful Cartan-compatible algebraic representation identifies the involution with inverse adjoint. The trace inner product gives ideal complements, the central radical and semisimplicity of the derived algebra. The adjoint trace identity gives positivity of the intrinsic derived Killing form. The algebraic root decomposition gives the splitting Cartan, differentiation of roots, one-dimensional root spaces, and containment in the derived algebra. The skew-adjoint argument proves that the chosen involution is minus identity on the original split Cartan, including its central part.

The algebraic Cartan convention is supported by Milne, *Introduction to Shimura Varieties*, Theorem 1.16 and Example 1.17(c), rather than by extending the semisimple Killing-form definition to an algebra with nonzero center. The original real group may be disconnected.

Comparison A1.2 now defines the canonical Lie coroot explicitly and proves its equality with the differential of the original algebraic coroot. The differentiated algebraic reflection has the form

$$
s(x)=x-\dot\alpha(x)H_\alpha,\qquad \dot\alpha(H_\alpha)=2.
$$

Its representative preserves the intrinsic Killing form. Hence $`H_\alpha`$ is orthogonal to the kernel of the restricted root and has the required normalization. The use of the algebraic rank-one homomorphism to place $`H_\alpha`$ in the derived algebra is the classical algebraic theorem; it does not assume the Cartan-compatible map sought in Theorem I.

Following the owner's correction of 2026-11-03, Comparison A1.3 uses the algebraic fixed subgroup. It is the closed equalizer of the algebraic involution and the identity, hence a smooth affine algebraic group in characteristic zero. The general real-point Lie comparison gives the original subgroup its embedded Lie structure. Compactness follows by intersection with an orthogonal group. The original covering preimage has the induced covering Lie structure, and a finite trivialization argument proves its compactness. The separate construction of exponential charts is removed from the Section 4 proof.

## Formal result and its exact scope

The new module is `LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicCorootDifferential`. Its public theorem
`Langlands.RealCoveringGroups.eq_coroot_of_lieEquiv_reflection`
proves that a Lie automorphism inducing the normalized reflection on the original Cartan identifies its reflection vector with Mathlib's existing canonical coroot. The private argument uses nondegeneracy of the restricted Killing form and double orthogonal complements. Killing-form preservation is deduced from the Lie automorphism.

This is a constituent of A1.2. It does not construct an algebraic root, its reflection representative, its original algebraic coroot, or the identification of their differentials with the supplied Lie data. It is deliberately not listed as a Lean witness for the full comparison. The module is imported by the existing real-covering-group collection.

The module and its dependencies build successfully. The formal theorem introduces no `sorry`, custom axiom, alternative coroot, or alternative root system. The three comparison entries retain their staged statuses; the existing period and spectral theorems retain their proved statuses.

The algebraic equalizer step is now verified in the existing `AlgebraicSubgroup` module. The two additional theorems are `mem_subgroupSchemePoints_equalizer_iff` and `isClosedSubgroupScheme_equalizer`. They apply to group schemes over an arbitrary base, with separatedness of the target required for closedness. They use Mathlib's original equalizer subobject and the existing point subgroup, and introduce no additional definition of a fixed subgroup. The module builds successfully, and both theorems depend only on the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Remaining full objective

| Required Section 4 assertion | Current evidence | Remaining requirement |
|---|---|---|
| A1.1. Original algebraic Cartan and Lie roots | Written proof supplied. Given the original closed split torus on real points and the induced Cartan involution in the compact-real-form sense, Lean verifies algebraic inversion on the Cartan and $`M=A[2]`$. A chosen lattice basis gives a verified isomorphism from $`M`$ to the corresponding product of sign groups. Finiteness of $`M`$ and its covering preimage is verified. | Verify the faithful Cartan realization, the algebraic tangent comparison, and the original root decomposition. |
| A1.2. Original algebraic coroot differential | Written proof supplied; normalized-reflection identification verified | Construct and differentiate the original algebraic reflection and coroot and apply the verified identification. |
| A1.3. Original compact subgroup Lie structures | The original smooth algebraic equalizer gives the Lie structure on its real-point subgroup. Both compactness assertions, both smooth embeddings, and the smooth central double covering and local diffeomorphism are verified. | Complete. The full natural tangent Lie-algebra isomorphism is a separate assertion. |
| I. Root homomorphisms and the coroot identity | Written proof supplied | Verify the original-object comparisons and apply the existing normalization, integration, diagonal comparison, and lifting results. |
| II. Compact rotations and sign uniqueness | Written proof supplied | Apply the formally verified form of I and the original compact subgroup constructions. |
| III. Periods and endpoint squares | Previously proved under stated hypotheses | Apply to the original root family after I and II. |
| IV. Integral and half-integral spectra | Previously proved for smooth periodic curves | Apply after II and III. |
| Metaplectic classification, commutator formula, centrality, Weyl invariance, and character action | Written proofs supplied in the corrected scopes; signed conjugation, centrality, spectral equivalence, actual quarter-rotation invariance, and the full quotient-character action on original isomorphism classes verified under the explicit comparison and integration hypotheses | Apply the original algebraic comparisons, identify the full Weyl action, verify the root-length classification, and identify the sign with the Cartan-integer exponent in Lemma 4.8. |
| Linear pseudospherical types and principal-series restrictions | All source assertions are stated. The Harish-Chandra finite-index argument, the two restriction formulas, and the comparison of unitarity sets have written proofs. | Verify the original geometric hypotheses and formalize the arguments. Retain the broader Type I assertion in part 1. |
| Highest-weight characterization of level, ABPTV Lemma 4.18 | The formerly omitted assertion now has a staged statement, written proof, and catalogue entry, with highest weights on an identity-component constituent | Verify the Cayley-transform, rank-two normalization, compact-weight, and component comparisons. |
| Supplementary general diagonal-cocharacter existence | Statement present | Complete existence, algebraic descent and uniqueness. |

No requirement in this table is discarded or replaced by the verified reflection constituent. The main goal remains active.

## Verification and workflow

The owner approved the installed `lean4` autonomous proof workflow in place of the unavailable legacy skill. A persistent native Lean language-server connection now supplies local diagnostics and proof states. File checks and dependency-aware builds are retained for completed constituents. The workflow state and command records are in the enclosing project's `tmp/section-four-proof-work` directory.

The local exponential argument has been checked through that connection up to the identity-neighborhood chart. It is supplementary analytic work and is no longer a prerequisite of A1.3. The general real-point comparison is now stated once in the existing real-point Lie entry; it remains formally unverified. The already proved topology and real-point closed-embedding results must not be confused with that stronger comparison.

## Further source coverage

The entry for Lemmas 4.5 and 4.11 now separates their hypotheses. Lemma 4.11 uses the broader hypotheses of Definition 4.1 and includes its fourth part, the character action. The written proof separates freeness and pairwise transitivity from nonemptiness, which can fail for an arbitrary cover in this scope. The formal progress and its remaining requirements are recorded in [the Lemma 4.11 review](abptv-lemma-four-eleven-2026-11-03.md).

Lemma 4.18 was absent from the catalogue and is now included once as `unitary_shimura.highest_weight_level`. Its statement takes the Lie algebra highest weight of an irreducible constituent on the compact identity component and defines the imaginary-root set component by component. It therefore retains possibly disconnected covers without assigning a character of a nonabelian compact Cartan. The written proof uses the source's Cayley-transform comparison; its normalization and the component argument still require formal verification. No narrower connected-cover proof is certified as the unrestricted statement.

The structural check reports zero errors and the same 22 preceding warnings. The correspondence check reports 697 matches, 69 Markdown-only references, three preceding Lean-only declarations, and no cross-mismatch. The design check retains the 15 preceding findings, with no finding in the changed algebraic-subgroup module. The equalizer proposition is added to the existing closed-subgroup entry; its preceding definitions and results remain unchanged. No original Section 4 construction assertion is promoted to proved on the strength of this constituent.

## Source requirements retained on resumption

The full text of Lemma 4.20 has three parts. Independence from the pseudospherical component character for a fixed group does not exhaust its scope. The finite-index unitarizability assertion in part 1 and equality of the unitarity sets for locally isomorphic split linear groups in part 3 remain explicit requirements of the objective. Their complete formulations and proofs must be included when the existing linear-group entry is completed; the source's distinguished-constituent restriction in part 2 must also be retained.

The new conditional results for Lemma 4.11, their exact hypotheses, the axiom examination, and the updated preview examination are recorded in `abptv-lemma-four-eleven-2026-11-03.md`. No additional theorem goal was created for its finite character arguments. The one new staged entry restores the formerly omitted source Lemma 4.18.

Lemma 4.8's commutator formula was also absent from the theorem statements. It is now retained as a corollary in the existing metaplectic-root entry, with its original simply connected hypotheses and explicit root-coroot pairing. Its Cartan-integer sign comparison remains formally unverified. This is an original Section 4 requirement and is included in the inventory above.

## Compactness and the remaining smooth comparison

On the original real points of the general linear group, the matrix entries and inverse entries generate the algebra of regular functions. Thus the existing matrix equivalence is a homeomorphism for the regular-function topology and the ordinary topology of invertible matrices. Applying the real-point closed-immersion theorem gives `isClosedEmbedding_generalLinearRealPointHom` for the original algebraic immersion.

In the faithful inverse-transpose realization the fixed subgroup is the inverse image of the orthogonal matrices under this closed embedding. The orthogonal matrices form a closed subset of the compact box of matrices with entries in $`[-1,1]`$. Their inclusion into the invertible matrices is continuous because inversion is transpose. This proves `cartanFixedSubgroup_compactSpace_of_closedImmersion` on the original subgroup. The covering projection is proper because its fibers are translates of its finite kernel and it is closed by the quotient property. Thus `preimage_compactSpace` gives compactness of the original covering preimage. These results use the original groups and inherited topologies.

The three theorem files passed local Lean examination without diagnostics. The five declarations examined depend only on `propext`, `Classical.choice`, and `Quot.sound`. The compactness verification assumes the faithful algebraic Cartan realization. It leaves the existence of that realization, the shared real-point Lie comparison, and the characteristic-zero smoothness assertion to be formally verified. Comparison A1.3 remains staged.

## The linear principal-series assertions

The staged linear-group entry now states the complete finite-index criterion, both identity-component restrictions, and the equality of unitarity sets for locally isomorphic groups. The written finite-index proof in the Harish-Chandra category uses semisimplicity under finite-index restriction and a sum of translates of the form on a summand. The principal-series proof uses the multiplicity-one spherical type to identify the restriction of the distinguished constituent. The comparison uses a common finite central cover of the connected groups. The general Type I assertion and formal verification remain explicit obligations.

The complete real-covering-group collection builds successfully with 9,061 jobs. The structural examination reports zero errors and twenty-two inherited warnings. The correspondence examination reports 717 matches and no cross-mismatches. The design examination retains fifteen inherited findings, with none in the changed theorem files. All four affected pages rendered successfully and were verified in the local preview. The proof workflow records five cycles out of eight with no consecutive stuck cycle. The Section 4 objective remains active.

## Resumed work on Comparisons A1.1–A1.3

The owner directed that Comparisons A1.1–A1.3 precede further work on the later assertions. In A1.1, `compactSubgroup_finite_and_sq_eq_one` proves the finite exponent-two assertion for the original real points of a split torus. The proof uses boundedness of powers and inverse powers under each character. Evaluation on a finite lattice basis separates the resulting sign-valued points. The given scheme isomorphism transports the result to the original torus, with its regular-function topology.

The original closed torus immersion pulls the compact fixed subgroup back to a compact subgroup on the torus. The image of this inverse image is precisely the original Borel intersection intersected with the original fixed subgroup. This proves `compactCartanIntersection_finite_and_sq_eq_one` with the prescribed closed split torus and compactness hypotheses, and `finite_preimage_of_finite` gives finiteness upstairs. This argument proves $`M\subseteq A[2]`$ and supplies the finiteness required later. The reverse inclusion and the original inversion identity remain to be formalized.

In A1.3, `smooth_equalizerSubobject_of_involutive` proves smoothness of the actual algebraic equalizer over $`\mathbb R`$ from smoothness and affineness of the ambient group. Its coordinate algebra is identified by the equalizer universal property with the quotient by the ideal of differences. Averaging an algebra lift with its involutive translate is multiplicative over a square-zero extension, and its invariance gives a lift on the quotient. The argument replaces the use of the general characteristic-zero smoothness theorem for this particular subgroup. The specialization to the original real-point fixed subgroup uses the actual induced involution. It leaves the real-point Lie comparison, the smooth inclusions, and the smooth restricted covering to be proved.

The algebraic geometry, tori, and real-covering-group collections build successfully together with 9,074 jobs. The five new public declarations use only `propext`, `Classical.choice`, and `Quot.sound`. The structural examination reports zero errors and twenty-two inherited warnings. The correspondence examination reports 720 matches and no cross-mismatches. The design examination reports no findings in the changed theorem files. The five affected pages rendered and were verified against the local preview. The proof workflow records six cycles out of eight with no consecutive stuck cycle.

## Algebraic inversion on the original Cartan

The theorem `eq_of_comp_squareRealPoints` proves that square real points of the actual split torus determine morphisms to every affine real scheme. A basis coordinate on the lattice separates any two lattice exponents by evaluating at a character whose values are integral powers of two. Dedekind's independence of characters then shows that a regular function vanishing on square points is zero. The original group of real points is abelian by the same lattice-character description.

The theorem `cartanInvolution_inverts_splitCartan` applies this separation to the morphism $`a\mapsto i(a)\boldsymbol\theta(i(a))`$ from the original closed split torus to the original affine group. On real points the Borel intersection is stable under the involution, and the product lies in the original compact Cartan intersection. The verified square-one assertion makes the morphism constant on squares. Algebraic separation gives inversion on the original Cartan and the exact membership identity $`M=A[2]`$. The proof of the original tangent and root comparisons is still required.

The combined build of the real covering groups and tori completed with 9,068 jobs. The three new declarations use only `propext`, `Classical.choice`, and `Quot.sound`. Both affected pages were rendered and verified in the local preview.

## Compactness from the compact real form

The declaration `cartanFixedSubgroup_compactSpace_of_compact_realForm` proves compactness of the original fixed subgroup directly from the definition of an algebraic Cartan involution. Scalar extension induces a closed embedding of the original real points into the complex points. Its image consists of the points at which every global regular function has real value. On that image complex conjugation acts trivially. The inverse image of the compact real form under this closed embedding is therefore the original fixed subgroup, with its inherited topology. Properness of the original covering projection gives compactness of its preimage. This compactness argument also supplies the hypothesis of the inversion theorem in A1.1.

The compactness theorem passed the Lean examination and the build of its module. The application to both original compact groups and the application to inversion on the original split Cartan were checked separately. All three proofs use only `propext`, `Classical.choice`, and `Quot.sound`. The two revised entries passed the structural examination and rendered in the local preview. The embedded subgroup structures and the smooth covering restriction in A1.3 remain outstanding.

## The smooth covering restriction

The Lie structure on the original inverse image of a given embedded Lie subgroup is now verified. The charts are obtained from the original covering branches, and the transition maps are restrictions of transitions on the base subgroup. The lifted projection is a local diffeomorphism. Continuity together with smoothness after the projection proves smoothness of the original multiplication and inversion. For the inclusion upstairs, smoothness follows by composition locally with an inverse of the ambient covering. The chain rule in the commuting square proves injectivity of its differential from injectivity of the base inclusion differential and invertibility of the restricted projection differential. The preimage retains the original subgroup topology, so the inclusion is a smooth embedding. The remaining step is to supply the embedded Lie structure on the original real fixed subgroup.

The covering module built successfully. The four covering declarations and their joint specialization to $`K=G^\theta`$ under the original smooth central double-cover hypothesis were checked using only `propext`, `Classical.choice`, and `Quot.sound`. The revised A1.3 entry passed the structural examination and rendered in the local preview.

## The original image subgroup

A smooth homomorphism that is a topological embedding with injective differentials induces an embedded Lie subgroup structure on its image with the inherited topology. The homomorphism identifies the source with its image by a group homeomorphism. Pulling back along the inverse gives the image its Lie structure, and the original inclusion is the composite of the inverse with the original smooth homomorphism. The chain rule gives injectivity of its differential. Lean verifies this transport in `embeddedImage_lieGroup` and `embeddedImage_subtype_smoothEmbedding`. The covering and image results use the same construction of a Lie structure along a local homeomorphism. The global real-point Lie comparison and its application to the algebraic fixed subgroup remain under verification.

## Sign coordinates on the original compact Cartan

The declaration `realPoints_subgroup_mulEquiv_signs` restricts the real-point lattice characters to a given basis. The inverse extends any assignment of signs to a character of the lattice. The declaration `compactCartanIntersection_mulEquiv_signs` transports this isomorphism to the original $`M`$ through the closed split Cartan and the verified equality $`M=A[2]`$. A separate examination chooses the basis from splitness and obtains compactness of $`K`$ from the compact real form. Both declarations and the specialization use only `propext`, `Classical.choice`, and `Quot.sound`. The index in the formal isomorphism is the lattice basis. The scheme-dimension calculation is in the written proof.

## Completion of Comparison A1.3

The real-point Lie group structure and smooth closed-embedding theorem are verified for every smooth affine real algebraic group. They apply to the original smooth algebraic equalizer of the involution and the identity. Its real points are the original fixed subgroup. Transport of the structure along the original closed embedding and pullback through the original covering give the two embedded Lie subgroups. The resulting restricted homomorphism is a smooth central double covering and a local diffeomorphism. Canonicity follows from automatic smoothness of the identity between compatible finite-dimensional real Lie structures.

The verified real-point results have their own proposition in the introduction. The broader comparison with the algebraic tangent Lie algebra remains staged. The map to points over the dual numbers is natural and injective at the identity, and its surjectivity and bracket comparison remain outstanding.

The Real Covering Groups topic built successfully. The axiom examination of the assembled A1.3 theorem and its real-point prerequisites found only `propext`, `Classical.choice`, and `Quot.sound`. The blueprint check found no errors, and the local theorem and section pages rendered successfully.

## Positivity on the original derived ideal

For a faithful real matrix representation satisfying the inverse-transpose identity, the differential is injective because its group homomorphism has finite kernel. Differentiating the inverse-transpose identity gives the negative-transpose identity on the image of the actual tangent Lie algebra. The trace inner product therefore makes $`-\mathrm{ad}(\vartheta X)`$ the adjoint of $`\mathrm{ad}(X)`$.

An element of the center of the actual derived ideal commutes with the ambient Lie algebra. Indeed, for each ambient $`Y`$, the bracket $`[X,Y]`$ lies in the derived ideal. Its squared norm is zero by adjointness and the fact that $`\vartheta X`$ is again central in that ideal. A central element of the ambient Lie algebra is orthogonal to every bracket and hence to the derived ideal. The original element is therefore zero. In an orthonormal basis of the derived ideal, the twisted intrinsic Killing value at $`X`$ is the sum of squared norms of the adjoint images of the basis. It is strictly positive for $`X\ne0`$ because the derived ideal has zero center. The verified implication from this positivity to centrality of the solvable radical supplies the corresponding conclusion of A1.1.

The inverse-transpose identity is required of the given faithful representation. Its algebraic existence from the compact real form and the identification of the original algebraic adjoint weight spaces remain to be verified.

The integrated declaration `exists_derived_cartanForm_posDef_of_algebraicGroup` applies this argument on the original real-point group. It differentiates the given algebraic involution, proves involutivity on the derived ideal, and derives centrality of the solvable radical. Its axiom examination uses only `propext`, `Classical.choice`, and `Quot.sound`. The updated A1.1 page rendered in the local preview.

## Linear comparison at the real identity point

For a smooth affine real group, the standard étale presentation used for the original real-point atlas supplies polynomial coordinates in the localization of the original coordinate algebra. A point over the dual numbers reducing to the identity has a unique localization because the denominator has nonzero constant coefficient. Two such lifts with the same localized polynomial coordinates are equal by formal unramifiedness. The ideal killed by reduction on the dual numbers has square zero.

The infinitesimal coefficients of the localized coordinates give the components of an ordinary tangent vector at the identity. For each coordinate, the product rule applied to its fraction expression shows that the point over the dual numbers associated to this ordinary tangent vector has the prescribed coordinate value. Hence every algebraic tangent vector at the identity is obtained in this way. The map to algebraic derivations sends $`v`$ to $`a\mapsto da_1(v)`$, with the coordinate algebra acting on $`\mathbb R`$ by evaluation at the identity. The verified bijection and linearity of directional differentiation give the real linear equivalence.

The underlying linear comparison is incorporated into the existing real-point comparison and A1.1 entries. The Lie bracket and original algebraic adjoint weight-space comparisons remain to be verified.

The Real Covering Groups topic rebuilt successfully. The tangent comparison, its evaluation formula, and its naturality use only `propext`, `Classical.choice`, and `Quot.sound`. Both revised blueprint entries rendered in the local preview.

## Bracket on the algebraic tangent space

Let $`A`$ be the original coordinate Hopf algebra, with comultiplication $`\Delta`$ and counit $`\epsilon`$. Regard the base ring as an $`A`$-module via $`\epsilon`$. The derivation $`d`$ at the identity extends to $`L_d=(\mathrm{id}_A\otimes d)\Delta`$. Multiplicativity of the corresponding map to dual numbers gives the Leibniz rule. Coassociativity gives $`\Delta L_d=(\mathrm{id}_A\otimes L_d)\Delta`$. The counit recovers $`d`$, and a left-invariant derivation is determined by its counit. The invariant derivations form a Lie subalgebra under commutators. Evaluation at the identity therefore gives $`[d,d'](a)=d(L_{d'}(a))-d'(L_d(a))`$.

The linear algebraic groups topic rebuilt successfully. The examined extension, equivalence, and bracket formula use only the standard axioms. The two revised blueprint entries rendered in the local preview. The written real-point comparison derives the action on regular functions by differentiating evaluation of $`\Delta(a)`$ in the second variable. Its formal verification remains outstanding.

The canonical affine-scheme isomorphism with the spectrum of global sections respects the group laws. Under this isomorphism, the multiplicative equivalence from points to algebra homomorphisms with convolution sends a point to evaluation of global sections. The scalar action on global sections induced by the affine group construction agrees with the action induced by the original structure morphism. Both comparisons passed Lean examination. Identifying the two coefficient actions at the identity and comparing the left-invariant actions on regular functions are the remaining steps in this bracket comparison.

## Completion of the real-point Lie comparison

The canonical affine group isomorphism preserves the identity. On coordinate algebras this identifies the counit with evaluation at the original real identity point. The existing tangent equivalence therefore takes values in derivations with the coefficient action defined by the counit. This identification preserves the value of each derivation on every regular function.

For each real point $`g`$, contraction of the first factor of $`\Delta a`$ by evaluation at $`g`$ gives the algebraic pullback of $`a`$ by left translation by $`g`$. Evaluation on a second point gives the value of $`a`$ on the product. Applying the identity derivation to the pullback gives evaluation of the algebraic invariant extension at $`g`$. By the chain rule this is also the derivative along the smooth left-invariant vector field. Evaluating the commutator of two such derivations at the identity proves bracket compatibility.

The declarations `realPointTangentLieEquiv`, `realPointTangentLieEquiv_apply` and `realPointTangentLieEquiv_natural` verify the Lie algebra isomorphism, its evaluation formula, and its compatibility with differentials of algebraic homomorphisms for smooth affine real groups. The original algebraic adjoint weight comparison and the existence of the Cartan-compatible faithful representation remain outstanding in A1.1.

The Real Covering Groups topic rebuilt successfully. All three declarations depend only on `propext`, `Classical.choice` and `Quot.sound`. The revised real-point and A1.1 entries were verified in the local preview.

## Adjoint actions and the differentiated algebraic weight equation

For an original real point $`g`$, fix the first argument of the algebraic conjugation morphism at $`g`$. On real points this gives the original smooth conjugation by $`g`$. The natural tangent Lie algebra isomorphism identifies its differential with the pullback action on algebraic tangent derivations. The declaration `realPointTangentLieEquiv_lieAdjoint` verifies this identification.

Let $`j`$ be the original algebraic group homomorphism from the torus to the ambient group, and let $`X`$ be a tangent vector satisfying the algebraic adjoint weight identity with regular scalar function $`b`$ on the torus. If $`r`$ is the faithful smooth matrix representation constructed from the algebraic embedding and $`\varphi`$ its differential, the identity on real points gives

$$
r(j(t))\varphi(X)r(j(t))^{-1}=b(t)\varphi(X).
$$

Differentiation at the identity in the direction $`v`$ gives $`[\varphi(dj(v)),\varphi(X)]=db(v)\varphi(X)`$. The differential $`\varphi`$ is injective and preserves brackets. Hence $`[dj(v),X]=db(v)X`$. The declaration `lieBracket_eq_differentiated_algebraic_weight` verifies this implication on the original point groups. The existence and structure of the full original weight decomposition remain to be verified.

The Real Covering Groups topic rebuilt successfully. The algebraic conjugation homomorphism, its adjoint comparison, and both differentiated weight declarations depend only on `propext`, `Classical.choice` and `Quot.sound`. The revised A1.1 entry was verified in the local preview.

## Differentiation of the original algebraic characters

Let $`A`$ be the real points of the original split torus $`\mathbf A`$. For $`p\in A`$, the split presentation defines a continuous homomorphism $`\gamma_p:(\mathbb R,+)\to A`$ by the values $`m(\gamma_p(t))=\exp(2t\log|m(p)|)`$ for lattice characters $`m`$. It satisfies $`\gamma_p(1)=p^2`$. The declaration `square_exists_oneParameter` verifies this assertion on the original real-point group. The homomorphism is smooth by the classification of continuous one-parameter subgroups of finite-dimensional Lie groups.

Suppose two algebraic characters have equal differentials at the identity. Their compositions with $`\gamma_p`$ agree by uniqueness of a smooth one-parameter subgroup with a given derivative. They therefore agree at $`p^2`$ for every $`p`$. The algebraic separation theorem for square real points gives equality of the characters. The derivative of the inclusion $`\mathbb R^\times\hookrightarrow\mathbb R`$ at $`1`$ is an isomorphism, so the conclusion applies to the scalar-valued differentials used in the adjoint weight equation. This is the assertion of `characterRealValue_mvfderiv_injective`. The spanning and zero-weight assertions remain open in the formal verification of A1.1.

The Real Covering Groups topic rebuilt successfully. Both declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`. The revised A1.1 entry was verified in the local preview.

## Spanning by adjoint weight vectors for the original split torus

Let $`\rho`$ be a faithful algebraic matrix representation of $`\mathbf G`$. The differential intertwines the original adjoint action with conjugation by $`\rho(g)`$ on matrices. For a tangent vector $`X`$ and a linear functional $`\ell`$ on the original tangent algebra, extend $`\ell`$ through a linear left inverse of $`d\rho_1`$. Thus $`g\mapsto\ell(\mathrm{Ad}(g)X)`$ is a linear combination of entries of $`\rho(g)d\rho_1(X)\rho(g)^{-1}`$. These entries are regular, since inversion on $`\mathbf G`$ and $`\rho`$ are regular. This gives `exists_evaluation_lieAdjoint_coefficient`.

Restrict the regular coefficients to the original split torus. In a split presentation with character lattice $`L`$, let $`m(a)`$ denote evaluation at $`a`$ of the Laurent monomial indexed by $`m\in L`$. The resulting finite sum is $`\mathrm{Ad}(a)X=\sum_m m(a)X_m`$. Applying $`\mathrm{Ad}(b)`$ for a point $`b`$ of the torus and comparing with the expansion at $`ba`$ gives $`\mathrm{Ad}(b)X_m=m(b)X_m`$ by linear independence of distinct monomial evaluations as functions of $`a`$. Setting $`a=1`$ gives $`X=\sum_m X_m`$. Differentiation gives the ordinary Lie weight equation for each $`X_m`$. The assembled statement is `exists_algebraic_adjoint_weight_sum`. The formal identification of the scalar weights with algebraic characters, and the zero weight and root multiplicity assertions, remain separate steps.

The Real Covering Groups topic rebuilt successfully. The regular matrix entry theorem, the split-torus weight sum, the regularity of the adjoint coefficients, and the assembled spanning theorem depend only on `propext`, `Classical.choice`, and `Quot.sound`. The revised A1.1 entry was verified in the local preview.

## Algebraic characters of the Laurent weights

In the split presentation of $`\mathbf A`$ by the group algebra $`\mathbb R[L]`$, each $`m\in L`$ defines a bialgebra homomorphism $`\mathbb R[z,z^{-1}]\to\mathbb R[L]`$ by $`z^n\mapsto e^{nm}`$. Precomposition preserves the convolution product and identity, since the map preserves comultiplication and counit. The natural map of represented point groups gives a homomorphism from the split torus to $`\mathbb G_m`$. The declaration `characterCoordinate_diagonalMonomialCharacter` identifies the pullback of $`z`$ with $`e^m`$.

Pulling these characters back along the given split presentation of the original torus gives the characters in `exists_character_weight_sum`. The declaration `exists_character_adjoint_weight_sum` gives the adjoint spanning assertion with the actual algebraic characters and their differentials, and the existing formulation with regular functions is its corollary. The zero weight, the full root comparison, and the one-dimensionality assertions remain separate.

The focused build through `AlgebraicAdjointComparison` completed successfully. The character construction, its coordinate formula, and both character-indexed weight sums depend only on `propext`, `Classical.choice`, and `Quot.sound`. The revised A1.1 entry was verified in the local preview.

## The adjoint weight spaces and the algebraic centralizer

Each adjoint eigenspace of the original split torus for a given algebraic character is contained in the Lie weight space for its differential. The former spaces span, and the latter spaces are independent because differentiation is injective on the characters. Thus the inclusions are equalities. The trivial character identifies the torus-fixed subspace with the zero Lie weight space.

If $`X`$ is fixed by the original torus, its smooth one-parameter subgroup commutes with all real points of the torus. Separation by square real points shows that conjugation by each point on the one-parameter subgroup fixes the algebraic inclusion. If the algebraic centralizer is the torus, the one-parameter subgroup factors through the original real torus, so $`X`$ lies in the image of its inclusion differential. The converse follows from commutativity of the torus. The geometric input in the written proof is [Milne, *Algebraic Groups*, Corollary 17.84](https://www.jmilne.org/math/Books/iAG2022.pdf).

The focused build verified the four declarations relating the adjoint eigenspaces, Lie weight spaces, fixed subspace, and differential image. Their proofs depend only on `propext`, `Classical.choice`, and `Quot.sound`. The formal zero-weight assertion has the algebraic centralizer equality as an explicit hypothesis.

Under that same hypothesis, the differential image is abelian and is exactly the zero ordinary weight space. Transport of the character differentials through the injective inclusion differential gives a spanning family of ordinary weights for this image. The splitting Cartan criterion now applies to the original real-point tangent Lie algebra in `torusDifferential_range_isCartanSubalgebra_and_isTriangularizable`. The comparison module rebuilt successfully, and the amended A1.1 entry was verified in the local preview. The algebraic centralizer theorem and the comparison with the original algebraic root system remain to be formally verified.

## Nonzero root spaces in the derived ideal

Let $`\mathfrak a`$ be a splitting Cartan of a finite-dimensional real Lie algebra $`\mathfrak g`$ with central radical, and write $`D=[\mathfrak g,\mathfrak g]`$. A nonzero root space is contained in $`D`$. A nonzero eigenvector of the original root gives the vanishing of that root on the center. Since the center and $`\mathfrak a\cap D`$ span $`\mathfrak a`$, the restricted root is nonzero. Inclusion into $`D`$ gives an injection of the original root space into the corresponding root space for $`\mathfrak a\cap D`$. The latter is one dimensional by the nondegeneracy of the Killing form on $`D`$, so the original nonzero space is one dimensional.

The declarations `finrank_rootSpace_and_le_derivedSeries_of_hasCentralRadical` and `bijOn_lieRoots_of_spanning_weights` passed the focused build and depend only on `propext`, `Classical.choice`, and `Quot.sound`. The latter result selects exactly the nonzero weights with nonzero weight spaces from a spanning family with distinct weights.

The declaration `torusDifferential_bijOn_lieRoots_and_finrank` applies the comparison to the original closed split torus under the algebraic centralizer and central-radical hypotheses. The nontrivial algebraic characters with nonzero eigenspaces on the original real points correspond bijectively to the nonzero Lie roots, and the corresponding Lie root spaces are one dimensional in the derived ideal. The written proof uses separation of regular functions on square real torus points to pass from the real-point condition to the algebraic weight condition. The comparison module rebuilt successfully, and the revised A1.1 entry was verified in the local preview.

## Algebraic adjoint weights over real algebras

The algebraic adjoint equation is conjugation of the original tangent point over dual numbers by the original torus point lifted as a constant point. The value of the algebraic character scales the infinitesimal coefficient. Over the coordinate ring of the original torus, equality of the two sides is equivalent to equality of both coefficients on every regular function of the original group. Evaluation at square real torus points gives this equality by the naturality and linearity of the tangent comparison. The separation theorem gives equality over the coordinate ring, and evaluation gives it over every commutative real algebra. This is the equivalence verified in `lieAdjoint_weight_iff_dualNumber_conjugation`.

The declaration `torusDifferential_bijOn_algebraicRoots_and_finrank` identifies the source of the root bijection with the nontrivial characters of the algebraic adjoint representation having nonzero weight spaces. It retains the algebraic centralizer and central-radical hypotheses. The geometric centralizer theorem and the Cartan-compatible faithful realization remain open in the formal verification of A1.1.

## The invariant form on the compact real form

Every entry of the original algebraic matrix representation is the evaluation of a single regular function over all commutative real algebras. Continuity of these functions and of their pullbacks under inversion gives continuity of the representation on the original complex points with values in the matrix units. The image of the compact real form is therefore a compact subgroup, stable under conjugation of matrix entries.

Haar averaging of the pullbacks of the standard Hermitian form gives a positive invariant Hermitian form. The conjugate form is invariant as well, and the sum has real coefficients. If $`H`$ is its matrix and $`z`$ belongs to the original compact real form, then $`\boldsymbol\theta(z)=\overline z`$, so $`\rho(\boldsymbol\theta(z))^{\mathsf T}H\rho(z)=H`$. This is the assertion of `exists_faithful_invariantHermitian_of_compact_realForm`. It establishes the identity on the original compact real form. Extension to the original group and passage to an orthonormal real basis are the remaining steps of the faithful realization.

## Descent and extension of the Cartan identity

Let $`F`$ be the fixed subalgebra of the complexified coordinate algebra under the involution induced by complex conjugation and $`\boldsymbol\theta`$. The canonical homomorphism from the complexification of $`F`$ to the original complexified coordinate algebra is an isomorphism, as follows by taking the real and imaginary parts with respect to the involution. A real evaluation on $`F`$ extends to a complex evaluation compatible with the involution. The declaration `compactRealForm_separates_of_fixedSubalgebra_realPoints` thus reduces separation on the original compact real form to separation by the real points of $`F`$.

Under this separation condition, each regular entry of the difference in the Cartan identity vanishes. The identity therefore holds over every real algebra. Factorization of the positive real Gram matrix as $`S^{\mathsf T}S`$ gives the inverse-transpose identity on the original real points. The declaration `exists_derived_cartanForm_posDef_of_compact_realForm_of_separates` then gives positivity of the twisted intrinsic Killing form on the derived ideal and centrality of the solvable radical. Density for the descended real algebra and the geometric centralizer of the original maximal torus remain formal prerequisites of A1.1.

## Real-point density for the Cartan identity

The real evaluations of a smooth integral real algebra with a real point separate its elements. The standard étale presentation at that point projects onto a nonempty Euclidean open set, on which polynomial evaluations are faithful. Clearing the denominator reduces the assertion to an integral element over the polynomial ring. A nonzero such element divides a nonzero element of the polynomial ring, by an annihilating equation with nonzero constant coefficient. Hence it cannot vanish on all real points. The declaration `eq_zero_of_forall_realAlgHom_of_smooth` establishes this argument.

The complexification of the original smooth geometrically connected group is integral. Reducedness is checked on the standard étale localizations by embedding them into reduced algebras over the fraction fields of the polynomial rings. For irreducibility, translations by complex points carry a nonempty irreducible open neighborhood to neighborhoods of all closed points. Distinct irreducible components are therefore disjoint, and connectedness implies uniqueness. The complexified coordinate algebra is the coordinate algebra of the actual pullback. The declaration `isDomain_complexification_of_geometricallyConnected` verifies its integrality.

The descended algebra $`F`$ is smooth by faithfully flat descent, integral by inclusion in the complexification, and has a real point by evaluation at the identity. The declaration `compactRealForm_separates_of_complexification_isDomain` uses these facts to remove the real-point separation premise for the original compact real form.

The assembled theorem `exists_derived_cartanForm_posDef_of_compact_realForm` proves positivity on the original derived ideal and centrality of the solvable radical from the Cartan involution and the original smooth geometrically connected affine group. The identification of the original torus differential with the zero weight space remains to be established from geometric maximality.

## Diagonal exponentials and maximality in A1.1

The declaration `exists_closedSplitTorus_of_diagonalExponential` proves that if a closed complex algebraic matrix group contains the diagonal exponentials of a real-linear family, it contains a closed split torus through which these points factor. The character lattice is generated by the real-linear diagonal entries. Differentiation at zero distinguishes their exponential characters. Independence of characters implies that the resulting exponential points separate regular functions, and the generating monomials and their inverses give a closed immersion.

The declaration `mem_maximalTorus_of_diagonalExponential` proves that if this family contains points separating the regular functions of a given maximal torus, every point of the family belongs to that torus. The proof factors the original torus inclusion through the constructed torus by the vanishing of its defining ideal. Maximality identifies the two closed subgroups.

The remaining application uses the differential image of the original split torus and each of the two components of an adjoint fixed vector under the Cartan involution. The square real points provide the required separating family after base change to $`\mathbb C`$. Membership of the resulting one-parameter subgroups descends to the original real torus, and differentiation gives the required zero-weight equality.

## Density and descent for the original torus in A1.1

The declaration `regular_eq_zero_of_eval_complexified_squareRealPoints` establishes density on the actual complexified subgroup. The affine pullback identifies the complexified coordinate algebra with $`\mathbb C\otimes_{\mathbb R}\mathbb R[\mathbf A]`$. For each square real point, evaluation on the two real components of a regular function agrees with its original real evaluation. If their complex sum vanishes on the square real points, both components vanish by density on $`\mathbf A`$.

The declaration `mem_realTorus_of_diagonalExponential` applies geometric maximality to the original base-changed subgroup. If the real family contains the original square points and its complexification has the stipulated diagonal exponential form, each of its points belongs to the original real torus. The descent follows by testing the real point on the defining ideal of the real subgroup. The evaluation vanishes after applying the scalar inclusion, which is injective.

The remaining step in the zero-weight comparison is to put the exponentials of the two Cartan components of an adjoint fixed vector into the stipulated diagonal form together with the torus Lie algebra, with the matrices evaluated on the actual complexified points. Differentiation of membership in the original real torus then gives the required image of the original inclusion differential.

## The complexified matrix realization in A1.1

The multiplicative pullback adjunction identifies the points of the base change of the real general linear group, on any complex test scheme $`Y`$, with the invertible matrices over $`\Gamma(Y,\mathcal O_Y)`$. The complex general linear group represents the same functor. Their isomorphism therefore preserves the entries of the original matrices. The declaration `isClosedImmersion_complexifiedMatrixRepresentation` proves that the original closed matrix realization remains a closed immersion, and `complexifiedMatrixRepresentation_apply_realPoint` identifies its value at the scalar extension of each original real point with the entrywise scalar extension of the original real matrix.

Conjugation by the scalar extension of a fixed invertible matrix is natural in the complex test scheme. The induced algebraic automorphism gives `exists_closedImmersion_complexifiedMatrixRepresentation_conj`, which realizes the actual complexified group by a closed immersion in any specified complex basis and computes its values on all original real points.

The declaration `matrixLieDifferential_neg_transpose` isolates the differentiation of the inverse-transpose identity used in the positivity proof. The same identity gives symmetry of the matrices from the torus Lie algebra and symmetry or skew-symmetry of the matrices from the two components under the Cartan involution. The proof of positivity on the derived ideal now uses this declaration.

## Consequences of the zero-weight equality in A1.1

Let $`\mathfrak a`$ be the differential image of the original split torus. Assume that the common zero eigenspace of $`\mathrm{ad}(\mathfrak a)`$ equals $`\mathfrak a`$. The declaration `torusDifferential_range_isCartanSubalgebra_and_isTriangularizable_of_zero_weight` combines this equality with the spanning family of differentiated algebraic weights to identify $`\mathfrak a`$ as a splitting Cartan subalgebra. With central solvable radical, `torusDifferential_bijOn_algebraicRoots_and_finrank_of_zero_weight` identifies the algebraic roots with the nonzero Lie roots, each with a one-dimensional root space in the derived ideal. The former centralizer hypotheses now enter only through the existing implications to the zero-weight equality.

The Lie comparison for a prescribed structure uses the identity of the original topological group. This identity is smooth in each direction. Its differential is a Lie algebra isomorphism, and the chain rule shows that it intertwines both the torus differential and the Cartan differential. These differential identities have been verified separately.
