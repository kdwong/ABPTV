# ABPTV reduction experiment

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

The first independently checked candidate replaces the repeated matrix and generalized-root-space proof for the imaginary-parameter Cartan element by specialization of the general diagonal theorem. The original and revised forms were compiled in separate directories. All three declarations in the module have identical kernel types and transitive axiom lists. The candidate saves 72 physical lines, with no removed modules or declarations. [Mathematical argument](reduction/geometry.md) · [Before-and-after kernel evidence](reduction/verification/positive-roots/comparison.json).

At this checkpoint the default Lean source tree is the unmodified reference. Candidate changes are held separately while the reference verification runs. No reduction in the default tree is claimed at this checkpoint.
