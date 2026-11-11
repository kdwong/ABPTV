# Project status reconciliation

Date: 2026-11-04.

The running local website served an earlier publication in
`../tmp/section-four-status-20261104/fresh-site`, whereas the preceding update had
refreshed `../tmp/site`. Consequently, the served entry for
`unitary_shimura.compact_root_rotation_construction` still said `staged`, although
the mathematical entry and its verified formal proof already recorded `proved`.
The generated overview also contained an obsolete assertion that both
root-rotation construction theorems remained outstanding.

## Recorded mathematical statuses

All 382 entries were compared with their published pages, individual records,
and dependency graph. Their statuses and direct dependencies agree without any
mismatch. The totals are:

| Recorded status | Entire knowledge project | ABPTV topic |
|---|---:|---:|
| Admitted | 250 | 1 |
| Proved | 77 | 67 |
| Formalized | 25 | 17 |
| Proposed (`staged`) | 29 | 28 |
| Awaiting definition review | 1 | 0 |

The ABPTV admitted entry is the root-rotation proof overview; it is not an additional theorem.
Formalized definitions do not establish existence, and every proved assertion
retains its stated hypotheses. No proposed theorem was promoted merely because
some of its constituent declarations were available.

Theorems I and II are proved under their unchanged hypotheses; see the
[Theorem I review](abptv-theorem-one-2026-11-04.md) and
[Theorem II review](abptv-theorem-two-2026-11-04.md). Results III and IV are proved
under their stated hypotheses. The two
principal unitarity assertions remain staged. The section catalogues retain
the distinctions between completed constituent results and the original
assertions still requiring proof.

## Publication corrections

The principal-result status table is now derived from the individual mathematical
entries, as are the section totals. The obsolete collective assertion concerning
Theorems I and II has been removed from the overview and Section 4 catalogue.
The complete site is regenerated, including every statement page, its individual
record, the dependency graph, and the numbered section guides.
The introductory README, `ABPTV.md`, and `START_HERE.md` also record the current
scope. Their obsolete claims that all entries were drafts or that only 32 or 33
ABPTV results were proved have been corrected.

The canonical local publication directory is `../tmp/site`. The local preview
serves this directory on its existing port, 8766. Responses use
`Cache-Control: no-store`, so later publications are not hidden by retained browser
responses. An already open page must be reloaded after publication.

## Verification

- The knowledge check reports zero errors and twenty-four pre-existing warnings.
- The reverse-reference check reports 921 agreeing references and zero
  cross-mismatches; 74 Markdown-only and three Lean-only references remain.
- All 382 published status badges and graph statuses agree with the mathematical
  entries, and all published direct dependencies agree with their `uses` fields.
- The overview and Section 4 guide record both Theorems I and II as proved.
- Both modified publication scripts pass Python syntax checks.

Theorem I now has a complete formal proof. Its written statement and both formal
theorem signatures agree exactly with the saved originals. Its axiom reports
contain only `propext`, `Classical.choice`, and `Quot.sound`. The general smooth
lift from every prescribed connected source double cover is also verified.
The separate Theorem I review records the complete-file and project checks.
The final whole-project `lake build` passed all 9,166 jobs. Its two preliminary
library-file read failures were resolved on retry. A subsequent declaration-name
collision in concurrent work was corrected by its owning chat before the final
successful build. The final comparison of all 382 published entries again found
no status or dependency mismatch.

An additional proved entry, `unitary_shimura.compact_rotation_product_periods`,
was added by another active task during this update. It is included in the final
totals and publication. The server's `--prepared` option preserves the checked
publication when further mathematical entries are being edited concurrently.

Browser automation stopped because the current Chrome URL could not be
established with sufficient confidence. No subsequent browser input was issued.
Automatic approval review also rejected the final HTTP verification with the
reason "blocked by policy". The publication files were checked directly, and the
server's startup record and listening port were verified; the rejected HTTP
check is not reported as passing.
