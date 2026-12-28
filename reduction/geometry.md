# Geometric Lie theory in the ABPTV formalization

## The algebraic Harish-Chandra category

Let $`K`$ be a possibly disconnected complex reductive algebraic group.
An action on a complex vector space $`V`$ is rational if every vector
belongs to a finite-dimensional invariant subspace and all matrix
coefficients are regular. The
[coaction of the coordinate ring](../lean/LanglandsLean/RepresentationTheory/HarishChandra/RationalRepresentations/RationalRestriction.lean)
is unique. Its contraction with a derivation at the counit gives the
differential. The [definition of a Harish-Chandra module](../lean/LanglandsLean/RepresentationTheory/HarishChandra/Modules/HarishChandraModules.lean)
uses this differential, the rational action of the entire group,
finite multiplicities, and finite generation over the universal
enveloping algebra. Neither connectedness nor a choice of a real
manifold enters this definition.

The argument of [Theorem 1.5](../lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/Theorem15.lean)
concerns isomorphism classes and restriction to the specified real form.
Its separate parametrization theorem uses connectedness of the compact
metaplectic group when passing from infinitesimal commutation to
commutation with the group. In general the action of a disconnected
group on the center of the enveloping algebra need not be trivial.

### The role of the real groups

| Result | Use of the real group |
| --- | --- |
| Sections 2–4 | The covering projection, its kernel, the real Cartan subgroups and restrictions of genuine characters are part of the assertions. |
| Section 5 | For the normalized principal series, the rational action on a simple subquotient extends compact translation. The [complexification](../lean/LanglandsLean/RepresentationTheory/HarishChandra/CompactGroups/CompactRealForm.lean) is specified. It identifies the regular functions with the smooth representative functions on the compact form. |
| Sections 6 and 8 | The comparisons use the indicated real points, Cartan maps, and normalized induction from the actual Levi subgroups. |
| Sections 9–12 | Real root rotations, their lifts and the action of the covering kernel determine the compact types and the signs in the Weyl actions. |
| Section 13 | The rank-one integrals and their meromorphic continuation determine the normalization of the original intertwiners. |
| Section 14 | Positivity refers to the compact real form and the real Lie algebra. For Lemma 14.8 the comparison of Hermitian forms takes place on a finite-dimensional Weyl group representation. |

The [convex hull argument](../lean/LanglandsLean/RepresentationTheory/HarishChandra/CompactGroups/CompactOrbitFixedPoint.lean)
gives the invariant positive matrix and the equivariant finite-dimensional
lift used in the real-group comparisons. The [long intertwiner](../lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/MetaplecticReflectionBound.lean)
is self-adjoint for the auxiliary form obtained by summation over the
finite Weyl group. This deduction uses the factorization of the
intertwiner, including at singular parameters.

## Historical comparison

The counts below refer to the earlier geometric development and the
individual revisions indicated there. The earlier statement of Theorem
1.5 used a differentiable action in its definition of a Harish-Chandra
module.

### Scope of dependence

At the reference revision the two declaration modules for Theorems 1.4 and 1.5 import 38 and 23 ABPTV-specific modules, respectively, counting the module itself. Their union consists of 49 modules and 8,181 physical lines. The import computation follows all project imports, including the shared foundations, before restricting the count to ABPTV-specific source. None of the 48 modules whose final name contains `Geometric` belongs to this union. These 48 modules comprise 12,062 lines. There are also 246 modules with `Cartan` in their final name, comprising 49,256 lines. The two classifications overlap. [Module inventory](baseline/modules.tsv).

The scope expands when one includes all numbered assertions. There are 81 distinct modules containing the assigned witnesses to the 56 numbered entries with a principal witness. Their import closure contains 1,762 ABPTV library modules, including 36 of the 48 geometric modules just described. Lemma 4.20 itself cites the comparisons with prescribed Cartan and torus maps. Its hypotheses and conclusions retain the actual geometric groups. The formal statement of Theorem 1.5 takes the conclusion of the orthogonal restriction comparison as an argument. Thus a computation starting with Theorem 1.5 alone does not measure the mathematical cost of establishing each premise. [Numbered statements and witnesses](baseline/numbered-entries.json).

### Dependencies in the compiled principal proofs

The distinction can also be measured in the compiled proofs. Starting at the actual declarations of Theorems 1.4 and 1.5 and following references in both types and proof terms gives 235 and 64 project declarations, respectively. Their union contains 278 declarations in 25 modules. Those complete modules occupy 4,444 lines. For Theorem 1.4 the calculation retains the Section 8 premise. For Theorem 1.5 it retains the parametrization, the two theta implications and the restriction comparison. The quantity 4,444 counts the entire modules containing the referenced declarations. [Compiled reference graph](verification/principal-support/support.json).

### Geometric support of the other numbered results

For this calculation the geometric family consists of all modules whose names contain one of the expressions listed in the accompanying inventory. This includes Cartans, tori, Borels, coroots, tangent spaces and Iwasawa decompositions. It comprises 403 modules and 90,478 physical lines. The assigned principal witnesses to all numbered entries import 348 of these modules, with 80,644 lines. The other 55 modules, with 9,834 lines, are enumerated individually. They include independent conjugacy and complementary-series statements. [Classification and per-module results](baseline/paper-module-uses.tsv).

| Numbered assertion | All imported ABPTV lines | Geometric ABPTV lines | Geometric lines imported exclusively by this numbered assertion |
| --- | ---: | ---: | ---: |
| Lemma 4.18 | 77,583 | 23,767 | 6,701 |
| Lemma 4.20 | 97,342 | 28,512 | 0 |
| Proposition 8.1 | 168,425 | 49,428 | 8,596 |
| Proposition 12.11 | 198,017 | 39,595 | 175 |

An exclusive line here belongs to a module imported by the witnesses of exactly one numbered assertion. The columns overlap across rows. The repeated construction of the split Cartan, the choice of positive roots, and the comparison of the two Levi subgroups enter at different points in Section 8. The geometric contributions to distinct rows therefore cannot be added to estimate a possible reduction. [All numbered assertions and section totals](baseline/paper-geometry.json).

There is also exact repetition beyond differences of notation. After removal of comments, blank lines and differences in indentation, 48,109 lines in the library belong to repeated runs of at least eight consecutive lines. Among the geometric modules there are 14,855 such lines, of which 12,520 occur in a run also found in another module. Each source line is counted once, including occurrences in the first copy. [Disjoint source ranges](baseline/repeated-ranges.tsv) · [Counting method](geometric_families.py).

## Three large geometric arguments

A second calculation identifies geometry by the mathematical expressions used in each source. The three families comprise real points of group schemes, differentiable Lie groups, and Lie algebras with their Cartan subalgebras. A module enters a family when one of its noncomment, nonimport lines mentions a listed construction. In total 34,520 lines explicitly mention such constructions, distributed over 1,482 files containing 328,795 physical lines. Of those files, 250, with 42,631 physical lines, lie outside the import closure of all assigned principal witnesses. [Counting expressions and results](baseline/geometric-dependencies.json) · [Every classified module](baseline/geometric-objects-by-module.tsv).

For a module $`M`$, consider all chains of imports beginning at any assigned principal witness. Associate to $`M`$ the modules reached only by chains passing through $`M`$, including $`M`$ itself. The size of such a family measures the part of the source for which $`M`$ is the sole point of access from these witnesses. Establishing a reduction requires identifying a common mathematical argument.

| Mathematical comparison | All lines reached exclusively through the comparison | Lines in modules using the specified geometric constructions |
| --- | ---: | ---: |
| Dominant Levi comparison | 27,225 | 25,735 |
| Highest weights of genuine compact types | 16,993 | 16,839 |
| Bijections of pseudospherical representation classes | 16,144 | 13,482 |
| Classical petite classification | 14,406 | 12,718 |

The dominant Levi comparison identifies the central character and the corresponding simple factors for the two real Levi subgroups. For Proposition 8.1 alone, 89,382 lines in files using geometric constructions are reached through that comparison. Among the witnesses for Lemma 4.20, 46,430 such lines are reached through the theorem for a prescribed Cartan map. Other numbered assertions share part of each family. [Import subtrees for every numbered assertion](baseline/geometric-dependencies.json).

The highest-weight assertion concerns every constituent on the identity component of the actual compact subgroup, a prescribed maximal torus and the componentwise coroots with the stated exceptions. Its conclusion uses the comparison with the reductive highest-weight test. For the class bijection, one theorem constructs the parametrized family of genuine constituents and another passes from occurrences to isomorphism classes. A replacement for either argument must identify the original compact representations and retain the action of the component group. [Highest-weight comparison](../lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalCompactTypeHighestWeight.lean) · [Class bijection](../lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/CoveringPseudosphericalClassBijections.lean).

## Differentiability orders in Lie theory

**Proposition.** Let $`k`$ be a normed field of real or complex type and let $`n`$ be a differentiability order at most $`C^\infty`$. Then the order required for Lie differentiation at $`n`$ over $`k`$ is at most $`C^\infty`$.

**Proof.** Mathlib's equality `minSmoothness_of_isRCLikeNormedField` identifies the required order with $`n`$. The assumed bound on $`n`$ gives the result. $`\square`$

This lemma replaces 713 separate proofs in 672 modules. The original and revised proofs of the inequality, the order witnesses they define, and the induced Lie group regularity witnesses agree by reflexivity. The common mathematical module and its imports are included in the net reduction of 1,161 physical lines. [All applications](verification/lie-regularity/applications.json) · [Lean equalities](VerifyLieRegularity.lean).

## The real points of an affine group scheme

Let $`G`$ be a group scheme over $`\mathrm{Spec}\mathbb R`$, and put $`G(\mathbb R)=\mathrm{Hom}_{\mathbb R}(\mathrm{Spec}\mathbb R,G)`$. Its group object in the over category and its topology on real points depend only on the structure morphism. Affineness supplies the Hausdorff property and continuity of the group operations. If the structure morphism is also smooth, the existing real atlas gives the charts and the Lie group structure. All eight identifications with the original formal constructions, including the topology and the charts as mathematical data, hold by reflexivity. Specialization replaces 514 local constructions in 83 modules and removes 345 physical lines after both general modules have been counted. [Identifications](VerifyRealGroupPoints.lean) · [Applications](verification/real-points/applications.json).

## The derived Cartan and its roots

Let $`F`$ be a field of characteristic zero, let $`\mathfrak g`$ be a finite-dimensional Lie algebra over $`F`$ with central radical, and let $`\mathfrak a`$ be a splitting Cartan subalgebra. Restriction to the Cartan in the derived ideal identifies the nonzero roots. The induced map identifies the span of the ambient roots with the dual of the derived Cartan. Consequently the canonical reduced crystallographic root system of the derived ideal transports to the span of the ambient roots. Each real assertion follows from the corresponding assertion over $`F`$ by specialization. The comparison for the diagonal element of a normalized $`\mathfrak{sl}_2`$ triple retains its own proof. Both complete modules were checked before and after the change. All fourteen original declarations have exactly the same types and transitive axioms. The two files together lose 126 lines. [Kernel comparisons](verification/cartan-restriction/comparison.json).

## Positive roots of an imaginary parameter

**Proposition.** Let $`\mathfrak g`$ be a finite-dimensional real Lie algebra with nondegenerate Killing form $`B`$. Let $`\mathfrak a`$ be a Cartan subalgebra whose adjoint action on $`\mathfrak g`$ is triangularizable over $`\mathbb R`$. For $`\nu\in\mathrm{Hom}_{\mathbb R}(\mathfrak a,\mathbb C)`$, define $`H_\nu\in\mathfrak a`$ by $`B(H_\nu,X)=\mathrm{Im}\nu(X)`$ for every $`X\in\mathfrak a`$. Suppose that $`D\colon\mathfrak g\to\mathfrak{gl}_n(\mathbb R)`$ is a faithful representation and $`D(H_\nu)=\mathrm{diag}(w_1,\ldots,w_n)`$. Write $`H_\alpha`$ for the coroot of $`\alpha`$ and $`\mathfrak g_\alpha`$ for its generalized root space. Then

$$
\lbrace X\in\mathfrak g \mid D(X)_{ij}=0\text{ whenever }w_i\le w_j\rbrace
=\sum_{\mathrm{Im}\nu(H_\alpha)>0}\mathfrak g_\alpha .
$$

**Proof.** Apply the established diagonal-Cartan theorem to $`H_\nu`$. It identifies the space on the left with the sum over $`\alpha(H_\nu)>0`$. For each nonzero root $`\alpha`$, the established coroot comparison gives $`\alpha(H_\nu)>0`$ if and only if $`\mathrm{Im}\nu(H_\alpha)>0`$. Substitution in the indexing set gives the assertion. $`\square`$

The specialized proof previously constructed a Cartan-stable subspace, decomposed it into generalized weight spaces, and checked matrix entries anew. The replacement uses the existing diagonal theorem and a reindexing of the same supremum of subspaces. The file loses 72 lines. All three original declarations in this module have identical kernel expressions for their types and identical transitive axiom lists. [Kernel comparisons](verification/positive-roots/comparison.json).

## Further repeated constructions

- **Conjugacy of Cartan involutions.** For two Cartan involutions of a Killing ideal, the positive square root of their product is realized by an ambient adjoint exponential. The proof with the additional fixed-space conclusion supplies the required conjugator in the theorem without that conclusion. The reductive deduction retains the action on the centre and the hypothesis that the centre and derived ideal span the Lie algebra. The four conjugacy modules were independently compiled in both forms, and the nine original declarations agree. [Verification](verification/cartan-conjugacy/comparison.json).
- **Compact and noncompact imaginary roots.** The two normalizations of an $`\mathfrak{sl}_2`$ triple share computations in the complexified Lie algebra. The compact case gives the negative of the conjugate opposite root vector. The noncompact case gives the conjugate. Any common theorem must carry this sign through the Killing-form normalization and the bracket.
- **Complementary series on geometric covers.** The versions with a prescribed positive Cartan map require that the specified tangent isomorphism carry the two Cartans and their positive systems to each other. The unconstrained version constructs the needed Cartan and chamber conjugations. Projecting from a theorem for a prescribed map requires first proving those hypotheses for the given map.

[Comparison of repeated proofs](baseline/repeated-bodies.tsv) · [Repeated source passages](baseline/repeated-passages.tsv).
