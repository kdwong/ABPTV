# The algebraic Harish-Chandra edition

The [catalogue](MAIN_THEOREM_PRESERVATION.md) records all 61 paper entries in
14 sections. Of these, 56 have assigned Lean declarations. Theorems 13.10 and
13.23 and Lemma 14.1 remain hypotheses. Conjectures 1.3 and 7.1 remain open.
The [mathematical assumptions](docs/knowledge/paper/admissions.md) and the
[verification record](docs/knowledge/reviews/algebraic-category-verification.json)
distinguish the hypotheses of each proof from its conclusion.

## Source comparison

| Edition or part | Files | Lines | Excluding comments and blanks |
| --- | ---: | ---: | ---: |
| [Earlier GitHub edition](https://github.com/kdwong/ABPTV/tree/975b0697b5c2249e2b5329775a985cd1792dda7d) | 2,211 | 439,843 | 362,176 |
| Compact experiment | 2,131 | 425,376 | 348,985 |
| Combined edition at the beginning of this revision | 2,080 | 404,458 | 330,844 |
| **Current project** | 1,542 | 317,322 | 260,429 |
| Current default target | 1,541 | 317,280 | 260,389 |
| Current real covering group directory and its import module | 1,411 | 294,841 | 243,293 |
| [Harish-Chandra library](lean/HarishChandra.md) | 26 | 3,413 | 2,414 |

The project has **87,136 fewer lines** than the combined edition.
The last three rows overlap. The project count includes
the shared mathematical foundations and the separate Cartan check. It excludes
dependencies, package configuration and maintenance scripts.
[Detailed counts](reduction/verification/algebraic-category/changes.json).

### Algebraic Harish-Chandra modules

| Change | Net change in lines |
| --- | ---: |
| Pairs, modules, restriction, subquotients and central characters | +56 |
| Invariant forms, radicals, multiplicities and reflections | −2,078 |
| The positive form in Lemma 14.8 and Theorem 14.2 | −216 |
| The compact orbit and equivariant lifts | −59 |
| Independent library including the comodule equivalence | +1,556 |
| Import of the library | +1 |
| Applications to central actions, simple quotients and equivariant lifts | −475 |
| **Total including new proofs** | **−1,215** |

The independently importable library contains 10 shared files
and 16 new ones. Before the general equivalence of rational actions
and comodules, the shared files contained 1,857 lines. They now
contain 1,966. The new files contribute 1,447.
Thus the library added 1,556 lines. Including one import and
subtracting the 475 lines saved in applications gives a net
change of +1,082 lines. These changes are already included
in the table above.

A further 1,532 lines were saved by sharing the arguments for
induction and spherical subquotients. These figures exclude the separate
removal of independent material. The [account of the real groups](reduction/geometry.md)
explains the uses of real points, covering maps and normalized intertwining operators.

### Scope of the reformulations

Of the 123 declarations assigned to paper numbers, 117 have the
same types by Lean's definitional equality after expansion of the retired
local definitions. The six reformulated declarations belong to Theorem 1.5,
Definition 5.5, Proposition 5.6 and Lemma 14.8. Of the six additional
declarations compared with this group, only the metaplectic parametrization
changed. A separate comparison of 47 supporting declarations, including
two in the first group, found no differences. These comparisons concern
the statements in the present mathematical setting. They do not assert
an equivalence with the former analytic category.

For [Definition 5.5 and Proposition 5.6](docs/knowledge/paper/05.md), let $`C`$
be the compact group of the real cover and let $`r:C\to K`$ be its specified
complexification. In particular $`r`$ is injective, its image is Zariski dense
and restriction identifies the regular functions on $`K`$ with the smooth
representative functions on $`C`$. The existence of such a complexification
for every real cover is outside the assertion. The distinguished quotient
is simple, the nonidentity kernel element acts by $`-1`$, and for each such
complexification the action of $`C`$ on the quotient extends uniquely to a
rational action making the quotient a Harish-Chandra module. The
class bijections refer to this category.

In [Theorem 1.5](docs/knowledge/paper/01.md) the occurrence of the
half-determinant and the invariant form are tested after restriction along
$`r`$. The deduction uses the parametrization, Lemma 14.1, Theorem 14.2
and the orthogonal restriction comparison. The separate
[metaplectic parametrization](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/CoveringPseudosphericalClassBijections.lean)
applies when the chosen family is realized by the normalized principal
series and the prescribed genuine half-determinant has level at most $`1/2`$.

For [Lemma 14.8](docs/knowledge/paper/14.md), averaging over the finite Weyl
group gives the auxiliary invariant positive definite Hermitian form.
The proof uses the Section 8 reduction, the necessary condition for
unitarity in Theorem 13.10 and factorization (13.12).

### Imports of the numbered results

The witnesses of the 56 assigned entries occur in 80 files.
Following their imports gives 1,528 project files.
Every ABPTV proof file occurs among these imports. Apart from the three catalogues,
the 10 remaining files belong to the independent Harish-Chandra library.
They contain 26 lemmas and theorems in 1,084
lines, including the results on the abelian category and its Serre subcategory.

All of these files belong to the default build. The [dependency table](reduction/verification/algebraic-category/numbered-support.json)
counts the project declarations occurring in the types and proofs of
each numbered result. In particular, the metaplectic parametrization and
the exhaustion theorem use the same normalized family.
Sharing a file with another theorem does not make one a consequence of the other.

### Cost of the proofs

In (8.3)(b), applying the linear Levi criterion separately and comparing its
conclusion with the goal reduced one individual check from 1,287 to 774 seconds.
The comparison at a dominant imaginary parameter remained expensive. One
individual check took 4,054 seconds. The [timings](reduction/verification/algebraic-category/times.json)
record elapsed times on this computer, including imports, under varying load.

The [Cartan lattice and center](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalCartanLatticeCenter.lean)
required 12,926 seconds for 381 lines.
Separating the construction of the lifted coroots increased this file to
445 lines and took 13,001 seconds in
a separate check. The shorter proof was retained. The profiler for the
longer version recorded approximately
6,260 seconds for elaboration and
6,290 seconds for writing the compiled module.
The intervals may overlap.

Using one Cartan retraction for both principal-series restrictions
reduced the [argument](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalGeometricBorelPrincipalSeries.lean) from
772 lines in four files to 297 lines in one. The four
earlier checks took 944 seconds in total. The combined proof
took 973 seconds under Lake and
618 seconds in a separate check.

The [pseudospherical class bijections](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/CoveringPseudosphericalClassBijections.lean)
illustrate a cost of sharing hypotheses. The four proofs now use a single
list of hypotheses, reducing 818 lines to 565.
Under Lake the combined file took 997 seconds,
whereas the four earlier files took 406 seconds in total.
The combined file took 1,758 seconds in a separate
single-threaded check. The measurements include different imports and
system loads.

Of the 859 files with recorded times and matching sources,
the following took the longest to check. The times include the cost of
loading dependencies. Checks made in parallel overlap.

| File | Seconds |
| --- | ---: |
| [OriginalCartanLatticeCenter](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalCartanLatticeCenter.lean) | 12,926 |
| [TypeDOriginalGenuinePetite](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeDOriginalGenuinePetite.lean) | 3,425 |
| [OriginalAlgebraicDominantComparison](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalAlgebraicDominantComparison.lean) | 2,988 |
| [TypeBOriginalLemma1210Matrix](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/TypeBOriginalLemma1210Matrix.lean) | 2,797 |
| [OriginalClassicalPetiteIdentity](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/OriginalClassicalPetiteIdentity.lean) | 2,588 |
| [ProductSphericalPetiteClassification](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/ProductSphericalPetiteClassification.lean) | 2,419 |

### Repeated statements

The comparison identified **75 redundant statements in 68 families** of
143 declarations. It takes account of implicit hypotheses and local instances.
In 63 families one common declaration remains. The other
5 families no longer require a local declaration.
Across all 68 families the length decreased from 3,268 to 2,262 lines, a saving of
1,006 lines including documentation and local options. Changes to applications
are included in the project count. The comparisons measure overlapping parts
of the project. Every paper number retains its own entry.

The earlier edition preserves independent
supporting proofs outside the present scope. Deleting an unproved auxiliary
assertion does not constitute a proof of that assertion.

---

# Historical comparison of the compact edition

This report and the inventories under `reduction/current/` describe the compact experiment before its integration on 12 December 2026. The [guide to Proposition 8.1](PROPOSITION81_CHECKPOINT.md) distinguishes that draft from the present proof.

The independent reference revision is `c3863ce916cae85f3bc6f228628ff3afd87627e1`. The local tag `reduction-baseline-20261123` preserves it. The experimental branch is `experiment/lean-70pct-reduction`. All dependency checkouts, compiler products and verification logs for the experiment are private to this clone. The paper blueprint retains the baseline scope of all numbered entries.

## Size at the reference revision

| Population | Files | Physical lines | Nonblank, noncomment lines |
| --- | ---: | ---: | ---: |
| RealCoveringGroups library and its import module | 2,115 | 430,030 | 356,768 |
| ABPTV-specific verification modules in the Lean root | 10 | 52 | 52 |
| **ABPTV-specific total** | **2,125** | **430,082** | **356,820** |

The physical count uses LF line boundaries and includes a final unterminated line. The second count removes line comments and nested block comments, retains literal strings, and counts each remaining nonblank line once. The inventory uses the exact Git blobs. It includes modules outside the default import closure. Of the 2,125 counted files, 124 lie outside that closure and contain 19,710 physical lines. No local project import reachable from the default root is missing from the source tree.

The shared algebraic geometry and algebraic group developments, the mixed top-level import file, package configuration and verification tooling, and the vendored or external libraries have separate entries or counts. Any new mathematical module used by the formalization counts towards the reduction, including a module outside the original directory. Growth of existing shared components attributable to a reconstruction must also enter the count. [Per-module counts, imports, reachability and digests](reduction/baseline/modules.tsv) · [Counts by population](reduction/baseline/counts.json) · [Counting procedure](reduction/inventory.py).

The recalculated upper bounds at reductions of 20%, 40%, 55% and 70% are 344,065, 258,049, 193,536 and 129,024 physical lines, respectively. The separate target of 126,000 lines is slightly stronger.

## Preservation and verification

The source freeze covers all 61 numbered entries, including all 570 distinct named declarations assigned to an entry or cited in the paper exposition and supporting declaration mapping. Every declaration has an identified source. Full original modules preserve section hypotheses and local definitions. The numbered assessment includes 56 entries graded complete at the recorded scope, three paper inputs, and two conjectures. Admission records distinguish explicit theorem hypotheses from foundational axioms. [Principal statements](MAIN_THEOREM_PRESERVATION.md) · [Original modules](reduction/baseline/statement-sources.zip) · [Admission uses](reduction/baseline/admission-uses.json).

The reference passed all 112 Python tests with the repository's blueprint compiler available. The knowledge check reported zero errors and 134 warnings. The reverse-reference check reported zero cross-mismatches, 115 Markdown-only links and 406 Lean-only links. The baseline design linter found 43 existing findings. The pinned Mathlib cache was fetched independently, and a fresh focused Lake build verified the petite rank-two relations, signed subset representations and type A spin signs. The default build and export of the full set of original elaborated theorem types require separate verification. The historical dependency export records 43,651 declarations and 206 arrows. Its conclusions are recorded with their original scope.

## Geometric reconstruction

The reference has 430,082 physical lines. At the geometric reconstruction checkpoint, the experimental tree contained 419,567 physical lines in 2,086 ABPTV-specific modules, of which 347,306 are nonblank and noncomment. The difference is 10,515 physical lines (2.445%). Every new ABPTV module is included. The current experimental commit preceding these working-tree changes is c5afa7c919e627467f88a349b6830f6079f214a7. The source changes await the complete build. [Current inventory](reduction/current/modules.tsv) · [Current counts](reduction/current/counts.json).

| Construction | Net physical lines saved | Verification |
| --- | ---: | --- |
| The roots positive on the imaginary part of a parameter, by specialization of the diagonal Cartan theorem | 72 | Three original declarations compared in the kernel. [Comparison](reduction/verification/positive-roots/comparison.json) |
| The roots and root span of a Cartan in the derived ideal, uniformly over a field of characteristic zero | 126 | Fourteen original declarations compared in the kernel. [Comparison](reduction/verification/cartan-restriction/comparison.json) |
| The bound on differentiability needed to give a smooth Lie group a specified lesser order of differentiability | 1,161 | One theorem replaces 713 proofs in 672 modules. The generic comparison of the resulting Lie group structures holds by reflexivity. The full build checks the individual applications. [Applications](reduction/verification/lie-regularity/applications.json) · [Generic comparison](reduction/VerifyLieRegularity.lean) |
| Transfer of the polynomial and braid relations for linear endomorphisms to a tensor factor | 15 | Ten original declarations compared in the kernel. [Comparison](reduction/verification/rank-two-tensor/comparison.json) |
| Affine real group schemes and their groups of real points | 345 | Eight equalities by reflexivity certify the original group object, topology, smoothness and Lie group constructions. There are 514 replacements in 83 modules. Both foundational modules and two full applications passed independent checks. [Applications and source digests](reduction/verification/real-points/applications.json) · [Definitional equalities](reduction/VerifyRealGroupPoints.lean) |
| Integral curves of left-invariant fields and the bracket of a differentiated automorphism | 121 | The pinned Lie-group library supplies left translation, global existence, smoothness, uniqueness and bracket naturality. All 26 original declarations, including the private mathematical lemmas, have identical kernel types and transitive axioms. [Comparison](reduction/verification/fundamental-lie-differentiation/comparison.json) |
| The conjugating element for Cartan involutions, with its action on the fixed space | 115 | The fixed-space result gives the weaker conjugacy, including the reductive case. All nine original declarations have identical elaborated types and axioms. [Comparison](reduction/verification/cartan-conjugacy/comparison.json) |
| Rank bounds from the squares of coordinates in the theta correspondence | 56 | A single comparison of the largest added square gives both rank inequalities. All thirteen original declarations agree. Theorems 1.4 and 1.5 were both checked again. [Rank bound](reduction/verification/theta-rank-bound/comparison.json) · [Principal statements](reduction/verification/principal-theorems/comparison.json) |
| Exponentials of Lie group elements | 40 | Uniqueness identifies the original parameter curve with the one-parameter subgroup in the pinned Lie group development. All eighteen original declarations agree. [Comparison](reduction/verification/lie-exponential/comparison.json) |
| Even sine moments in the rank-one intertwining integral | 51 | The even exponent is obtained at the positive real parameter $`s=2n+1`$. All seven original declarations agree. [Comparison](reduction/verification/rank-one-sine-moments/comparison.json) |
| The generators of the joint action of the compact group and the Lie algebra | −4 | All 26 original declarations agree by kernel conversion, including the defining terms and original axioms. [Comparison](reduction/verification/algebraic-joint-generators/conversion.json) |
| Equivariant lifting and the distinguished simple subquotient for a semisimple compact action | −65 | The formerly smooth lifting and simple-subquotient assertions follow from the algebraic results. All eight original assertions and definitions agree literally, including the four private lemmas. [Comparison](reduction/verification/semisimple-distinguished-type/comparison.json) |
| Removal of filesystem writes and the wait for an external proof from the Section 8 dominant comparison | 49 | The retained tactic was checked separately. Verification of the entire comparison belongs to the complete build. |

The differentiability theorem and the constructions for real points contribute three new modules. Section 8 lists its supplementary withdrawals separately. The Lie algebra, its derived ideal, the Cartan, and the normalized coroots in the restriction theorem retain their original definitions. Tensor products and endomorphisms in the petite-type relations retain their original meanings. [Mathematical arguments and remaining comparisons](reduction/geometry.md).

## Proposition 8.1 in the compact edition

The two principal files for Proposition 8.1 decrease from 2,048 to 1,637 physical lines. The proof-specific files decrease from 33,721 to 16,113 lines relative to the paper formalization at the reference revision. The fixed scope for the latest pass decreases from 32,229 to 16,113 lines, a reduction of 16,116 lines (50.005%). The compact edition contains 398,225 ABPTV-specific physical lines, 31,857 fewer than the reference revision. Lean checked the revised shared split-centre lemma and the explicit differential-range argument in separate checks. The covering diagnostic passed the split-centre inducing data and found three type-valued families that needed an explicit result type. That correction also passed separately. Full build 15 is checking the installed sources and refreshing the compiled prerequisites of both Levi equations. [Exact counts, mathematical reductions and verification](reduction/proposition81.md).

The saved checkpoint of 2 December 2026 records 59 of 64 proposition-specific modules compiled, with the ordinary full verification still active. The complete 50.005% reduction remains unverified. [Saved sources, verification state and resumption instructions](PROPOSITION81_CHECKPOINT.md).

## Foundations of the whole project

The import relation has 189 ABPTV modules with no earlier ABPTV module among their direct prerequisites. Measured upwards from the bottom of the project, the covering-subgroup construction is used transitively by 1,366 modules, the Cartan involution by 1,328, the differential of group automorphisms by 1,320, and the one-parameter subgroup construction by 1,204. These figures include the defining module. [Complete ordering of foundations](reduction/baseline/project-foundations.tsv).

Within the 2,114 files under the main mathematical directory, 92,047 nonblank, noncomment lines lie in the recognized statements of 8,210 theorems and lemmas, and 188,511 occur strictly after their statement boundaries inside the proofs. The remaining 75,041 include definitions, instances, imports and commands. Retaining the two categories outside those proof bodies verbatim would retain 167,088 nonblank lines even before supplying these proofs. The computation identifies 154 pairs of modules that share at least ten distinct passages of six proof lines under the stated normalization. [Source counts](reduction/baseline/proof-footprint.json) · [Parallel arguments](reduction/baseline/parallel-proofs.tsv) · [Method](reduction/foundations.py).

## Scope of the larger geometric developments

The 403 modules whose names refer to the selected geometric subjects contain 90,478 lines. Of these, 9,834 lie outside the import closures of all assigned primary paper witnesses. A separate count based on the actual occurrences of geometric constructions identifies 34,520 lines mentioning such constructions in 1,482 modules. Whole modules can contain several different subjects. [Module classifications](reduction/baseline/geometric-objects-by-module.tsv) · [Numbered results and geometric modules](reduction/baseline/paper-geometry.json).

Across all numbered entries, every import path to modules totalling 27,225 lines passes through the dominant Levi comparison. The analogous totals for the compact highest-weight comparison, the pseudospherical class bijection, and the classical petite classification are 16,993, 16,144, and 14,406. These are sizes of supporting developments. The compact edition preserves the algebraic module and covering-group foundations. Independent supplementary assertions subsequently withdrawn from Section 8 are listed individually in the [Section 8 inventory](reduction/verification/proposition-8-1/supplementary-results.json). [Dependency calculation](reduction/baseline/geometric-dependencies.json).

## Algebraic deductions for Harish–Chandra modules

The deduction of Theorem 14.2 from the ordered-coordinate statement of Lemma 14.8 has been compiled with ten ABPTV modules, comprising 1,304 physical lines. The original deduction imported eighteen modules, comprising 2,868 lines. The test includes the published bound and all original theta hypotheses. The thirteen declarations of the two theta modules have literally equal exported types, defining terms for definitions, and transitive axiom lists. These figures describe the prerequisites of the deduction. The whole-project count above includes every retained geometric development. [Kernel comparison](reduction/verification/algebraic-theta-unitarity/comparison.json).

For the compact type $`\mu`$, the space $`\mathrm{Hom}_K(\mu,Q)`$ for the original quotient $`Q`$ is the relevant multiplicity space. An equivariant isomorphism of quotients identifies these spaces by postcomposition. A surjection of compact groups identifies them after pullback of both representations. The given double cover and its central action enter through the actual compact group. The realization of the infinitesimal action on an induced representation, and the explicitly stated theta correspondence, have independent mathematical content.

The isolated complete experimental build reported an allocation failure in the compiler while processing the original compact rank-one integral. The same whole module subsequently passed an independent focused compilation. The full reference build continues independently. The original Section 8 proof command also requires an unpublished filesystem directory even on the identity proof. A separate execution reproduced the missing-directory error. The experimental proof command passes the same identity test. The status of the *entire* Section 8 proof requires the normal project build. [Verification record](reduction/verification/checks.json).

## The spherical fundamental parallelepiped as a comparison

The recovered spherical fundamental-parallelepiped development and its type $`B`$ application contain 13,711 added lines. The published form contains 2,261 added lines on the same basis, a reduction of 11,450 (83.51%). Retiring 114 files removed 11,736 lines, and the retained and shared sources grew by 286. The unchanged predicate concerns the distinguished subquotient of the original spherical principal series. A single comparison of its long intertwining form with the Cartan multiplicity space gives all simple-coroot inequalities from the reflection obstruction. The 54 published files agree with the frozen experimental reference, which already incorporates this reduction. The recovered draft and the publication formulate the accepted Section 13 input differently. The supplied historical comparison establishes no equivalence of those two hypotheses. [Independent comparison](reduction/verification/fpp-example/comparison.json).

## Principal statements and checks

The 122 named witnesses of the numbered results retain their original written statements. Of 570 declarations cited in the reference catalogue, 543 have identical written statements and 27 are the supplementary assertions withdrawn from Section 8. The references to all 19 directly written axiom or admission sites retain their original declarations. The immutable and reconstructed versions of Theorems 1.4 and 1.5 were compiled and compared independently, including the surrounding declarations in both modules. All nine kernel types, universe and binder data, and transitive axiom lists agree. The Section 8 comparison and Theorem 13.24 remain hypotheses of Theorem 1.4. The parametrization, the two Section 14 inputs, and the restriction comparison remain hypotheses of Theorem 1.5. [Source comparison](reduction/current/source-preservation.json) · [Elaborated expressions and axiom comparisons](reduction/verification/principal-theorems/comparison.json).

The two principal theorem proofs together reach 278 project declarations in 25 modules when both types and proof terms are followed. The much larger numbered supporting results have their own independent mathematical content. [Closure of the principal proofs](reduction/verification/principal-support/support.json).

At the earlier comparison, the experimental tree passed all 112 Python tests. The knowledge check had zero errors and 133 warnings, and the reverse-reference check retained 5,111 matches and zero cross-mismatches. The 43 design findings agreed individually with the reference after line numbers were omitted. The Section 8 report records the comparisons of declarations and their axioms for that draft. [Section 8 verification](reduction/proposition81.md). The baseline Python, design, and blueprint results are recorded above. The 70% physical-line target has not been reached.
