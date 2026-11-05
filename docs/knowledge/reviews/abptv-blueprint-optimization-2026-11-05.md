# Blueprint organization and verification, 5 November 2026

## Mathematical exposition

The Section 4 and Section 5 catalogues now place the outstanding original
assertions before the supporting results. Section 5 retains all 61 existing
links, arranged according to compact extension, central characters, and the
distinguished constituent. Its summaries specify the comparisons still needed
to apply the established conditional theorems to the original groups.

Two stable Section 4 entries were revised:

| Entry | Previous word count | Revised word count |
|---|---:|---:|
| Algebraic Cartan subgroups and their real Lie roots | 4,635 | 2,533 |
| Cartan-compatible root homomorphisms in the semisimple setting | 2,140 | 1,484 |

The reductions remove repeated explanations and separate substantive
auxiliary assertions from their proofs. The principal statements, hypotheses,
identifiers, dependencies, proof statuses, and Lean references are unchanged.
Independent mathematical review checked the normalization signs, derived-ideal
arguments, and the zero-weight argument using diagonalization, maximality,
real descent, and differentiation. No new theorem completion is asserted.

## Presentation of proofs

The previous renderer placed all text following the first proof marker inside
one proof, including subsequent independent lemmas and propositions.
`scripts/proof_sections.py` now separates individual proofs in both theorem
pages and dependency-graph details. Subsequent statements and remarks remain
visible. Mathematical text and verification metadata are preserved.

In the verified publication, 88 pages have multiple separately displayed
proofs. The endpoint and Weyl comparison page has 40 proofs; the cocharacter
conjugation page has 60. These two actively changing source entries were not
rewritten during this revision.

## Subsequent work

The [workflow](../../02-agent-workflow.md) now distinguishes focused checks
from full-project checkpoints and requires completion under the original
hypotheses. It removes repeated publication and obligatory issue creation for
each auxiliary lemma. The README and Start Here guide refer to that workflow
instead of maintaining conflicting procedures.

For Sections 4 and 5, subsequent work should establish the missing comparisons
listed in the original assertion entries and then apply the proved results.
The finite-length formulation of the distinguished constituent remains
separate from the already established multiplicity-one subquotient assertion
for an ambient module of arbitrary length.

`scripts/refresh_blueprint.py` checks and renders a private copy of the
sources, records its content hashes, and replaces a local publication only
after verification. It retains the previous publication on failure and
prevents competing refresh commands from replacing the same destination.
The narrow declaration-index correction recognizes named explicit universe
parameters without modifying Lean declarations or suppressing diagnostics.

## Verification and scope

- All 52 automated checks passed.
- The captured knowledge sources passed with zero errors and 27 warnings.
- Reverse references reported 1,492 agreements, 76 Markdown-only references,
  five Lean-only references, and zero conflicting references.
- All 426 published statements have consistent graph and individual records.
- Browser inspection covered both revised catalogues, both revised proof
  entries, the endpoint and cocharacter entries, and the dependency-graph
  detail. No mathematical rendering errors, concealed independent statements,
  or horizontal overflow were found on the six full pages.
- The revised prose received independent mathematical review. No Lean source
  was changed and no additional whole-project Lean build was started.

No duplicate mathematical identifiers were found. Every proved ABPTV entry
has a recorded dependent; these observations do not establish that all
mathematical redundancy has been eliminated. Deletion of such results was
not justified by this review.

The existing design check reports 19 findings in Lean sources outside this
revision. Five Lean files exceed the stated 1,000-line limit:
`AlgebraicAdjointComparison`, `AlgebraicImaginaryCentralizer`,
`CocharacterFiltrationAlgebraPoints`, `CocharacterFiltrationScheme`, and
`RealPointsLieStructure`. Their reorganization remains separate from this
expository revision and must be coordinated with ongoing proof work.

The separate verified publication is available in `../../../../tmp/site-optimized`.
Its `publication.json` records the precise sources and verification scope.
The previous preview services and other running proof checks were preserved.
No commit or remote publication was performed.
