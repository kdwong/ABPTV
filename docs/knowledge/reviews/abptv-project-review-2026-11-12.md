# ABPTV formalization assessment — 12 November 2026

This assessment concerns the local mathematical sources on 12 November 2026.
Concurrent investigations remain in progress. A recorded proof status and a
fresh verification of the complete project are distinct assertions.

## Mathematical progress

The numbered catalogue contains 61 entries. The following counts are obtained
from the same catalogue used for the progress report; Lemmas 4.18–4.20 are
included once.

| Recorded status | Number |
| --- | ---: |
| Proved assertions | 13 |
| Formalized definitions | 11 |
| Partial formalizations | 16 |
| Without a completed formalization | 18 |
| Conjectures | 2 |
| Accepted unproved paper input | 1 |

The assertions recorded as proved are 3.5, 4.5, 4.8, 4.11, 4.18–4.20, 5.1,
5.2, 5.4, 5.6, 6.4, and 10.2. Definition 5.5 includes existence and uniqueness
of the distinguished constituent. Consequently, these counts by numbered
heading do not measure the amount or difficulty of completed mathematics.
Theorems 1.4 and 1.5 remain incomplete.

The principal statements examined in Sections 4–5 retain the prescribed Borel,
the relevant connected-cover hypotheses, and the componentwise conditions on
compact representations. Lemmas 4.19–4.20 concern algebraic
$(\mathfrak g,K)$-modules, including the stated disconnected-group case.
The central-character assertions in 5.1 and 5.6 use the corrected exclusions:
$\operatorname{Sp}(4n,\mathbb R)$ for $n\geq1$ and
$\operatorname{Spin}(r+1,r)$ for $r\geq2$. Their completion refers to those
corrected assertions, not to an unqualified literal transcription of the
printed paper.

The incomplete general finite-generation and finite-length assertions for the
full induced representation do not, by themselves, invalidate the
distinguished-constituent theorem. Likewise, the constructed compatible torus
does not use the unfinished alternative theorem in `BorelStableSplitTorus`.
Dependence must be assessed for the particular declaration under consideration.

## Corrections

1. In [Section 1](../paper/01.md), $\operatorname{SO}(n+1,n)$ is now correctly
   described as the determinant-one subgroup of $\operatorname{O}(n+1,n)$.
   The previous description as a connected component was incorrect.
2. The description of Definition 1.7 and its
   [coverage record](../paper/status.json) now acknowledge the proved character
   comparison of Lemma 6.4. The full Cartan image assertion of Lemma 6.3 remains
   separate.
3. [Section 13](../paper/13.md) now states the rational or meromorphic meaning
   of the formulas in 13.7, 13.18, and 13.19. Evaluation at a parameter requires
   that the corresponding expression be defined; extension across a removable
   singularity is distinguished from evaluation at a genuine pole.
4. [Section 5](../paper/05.md) now distinguishes the completed type-$B$ class
   calculation from an alternative explicit cocharacter-coordinate argument
   whose coordinate comparison is still required. The latter does not remain
   an obligation of the existing proof using projected simple-root endpoints.
5. The design check now examines mathematical entries in every section
   subdirectory, including proposed entries, and checks the placement of
   definitions in representation theory and the established affine-group
   location. Previously those entries or locations could escape this check.
6. The blueprint preparation now preserves extended-length Windows paths for
   its private source copy. A long destination path previously prevented the
   sources from being copied, before mathematical references could be checked.

No Lean statement or proof was changed in this assessment.

## Organization and remaining mathematical work

All 933 local modules cited by the mathematical entries were reachable from the
main Lean file at the final examination. The 78 local modules outside
that collection of imports had no module citation in the admitted or proposed
entries. Their absence is therefore not, by itself, a defect. Unfinished work
should not be removed merely because it is not yet cited.

The existing single project and paper-ordered blueprint should be retained.
Further consolidation should concentrate on the following mathematical
obligations, reusing established definitions and comparison theorems.

1. Complete the associated Cartan comparison in 6.3 and the Levi reduction in
   8.1, preserving the original groups and inducing parameters.
2. Complete the petite-type comparisons in 10.9 and 12.11 together with the
   intertwining assertions 13.7, 13.10, and 13.13–13.19. These supply the
   hypotheses needed for the subsequent positivity arguments.
3. Establish 13.21, 13.22, and 13.24 with their actual representation-theoretic
   hypotheses. The unproved external assertion 13.23 must be accounted for
   separately; acceptance of the paper input 9.2 does not establish 13.23.
4. Complete the oscillator-representation and stable-range comparisons in
   Section 14 for Theorem 1.5.

The next common verification should use one fixed collection of sources and
its prescribed dependencies. Separate proofs checked with different
prerequisites cannot be combined into a new complete-project verification
without checking their compatibility. This is a higher priority than further
reorganization of the mathematical definitions.

Two proof files exceed the prescribed 1,000-line limit:
`PseudosphericalWeylInvariance` and `ShortRootRankTwo`. Their eventual division
should follow the mathematical subjects of their lemmas and preserve the
existing principal declarations. The active arguments were not reorganized in
this assessment.

## Verification limits

A fresh check of `LanglandsLean.lean` stopped because the compiled prerequisite
`AffineEtaleDifferentials` was absent. Separate checks of
`OriginalPseudosphericalClassBijections` and `OriginalDistinguishedConstituent`
also stopped at absent compiled prerequisites. Thus this assessment does not
provide a new complete Lean verification or a new transitive-axiom certificate.
Absence of a compiled prerequisite is not evidence that the corresponding
mathematical statement is false.

An earlier inspection found 522 cited modules without compiled files in the default
location and 49 whose compiled files were older than their sources. These are
observations about that location, not a denial of verification in separately
recorded environments. Dates alone do not establish equality of mathematical
sources. Existing verification records retain their original scope.

The design check reports the same 34 pre-existing findings before and after its
correction. No new finding was introduced. All 85 tests of the supporting
verification and report preparation passed. The mathematical catalogue check
reported zero errors and 31 warnings. The reverse-reference check reported
zero contradictory cross-references, with 100 references lacking a reverse
annotation and 316 reverse annotations absent from the corresponding lists.
These annotations should be reconciled only after the relevant mathematical
assertions have been compared; their presence is not a proof certificate.

A focused Lean check identified an unresolved bracket identity in the new
`CompactA2Level` proof. Concurrent work corrected this proof before the
proposed edit from this assessment was applied. The resulting file passed a
fresh Lean check, and its import through `LinearPetiteRotation` is present.
This successful check does not establish the remaining hypotheses needed to
apply the rank-two calculation to the original group.

The complete blueprint refresh correctly refused to replace the previous
edition because mathematical sources changed while they were being copied.
The catalogue and reverse-reference checks were therefore performed directly
on the local sources. They do not constitute verification of a single fixed
edition of the entire project. The offline progress report was regenerated
from the corrected entries.

Detailed counts, source hashes, and verification records are retained locally
in `../tmp/project-review-20261112/`, relative to the repository root.
No complete-project verification or publication is claimed.
