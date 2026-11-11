# ABPTV: unitary Shimura correspondences

This repository develops a mathematical blueprint and Lean formalization of
Adams–Barbasch–Paul–Trapa–Vogan, *Unitary Shimura correspondences for split
real groups*, JAMS **20** (2007), 701–751
([paper](https://doi.org/10.1090/S0894-0347-06-00530-3)).

## Reading and progress

- [Paper blueprint](ABPTV.md): the fourteen sections, in the order of the paper.
- [Offline progress report](progress.html): the status of every numbered result,
  the verified part, and the remaining assertion. On GitHub, download the raw
  HTML file and open it in a browser.
- [Supporting results](docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/topics.md):
  prerequisite definitions and proofs, with references to their Lean declarations.

The report of 11 November 2026 records **61 numbered entries**:

| Coverage | Number |
|---|---:|
| Proved in Lean | 7 |
| Definition formalized | 7 |
| Partially formalized | 23 |
| Not formalized | 22 |
| Conjecture | 2 |

These counts concern the numbered paper entries; supporting lemmas are counted
separately. A conditional theorem or a proved special case does not establish
the full paper assertion. The principal unitarity theorems remain outstanding.
Lemmas **4.18–4.20 belong to the single Section 4 page**. Lemma 4.20 is stated
in the algebraic $(\mathfrak g,K)$-module category.

## Repository organization

| Location | Contents |
|---|---|
| `docs/knowledge/paper/` | Numbered paper statements, mathematical proofs, and Lean correspondences; `status.json` records their coverage. |
| `docs/knowledge/nodes/` | Supporting mathematical entries, including the required algebraic and Lie-theoretic foundations. |
| `docs/knowledge/staged/` | Statements whose formalization remains incomplete; included in the same blueprint. |
| `docs/knowledge/reviews/` | Scope assessments and verification records. |
| `lean/LanglandsLean/` | ABPTV proofs and their required foundations, in one Lean library. |
| `lean/vendor/` | Selected external mathematical sources, with their original licences and source revisions. |
| `scripts/`, `tests/` | Blueprint generation, status reporting, and their checks. |
| `docs/design/review-prompt.md`, `docs/01-design-conventions.md`–`04-design-ledger.md` | Design decisions and mathematical review requirements. |

The existing `LanglandsLean` module names and mathematical identifiers are
retained so that proof references remain stable. They belong to this single
ABPTV project. Unrelated inherited material and obsolete generated pages have
been removed; their earlier versions remain in the repository history.

## Build and local reading

Run `lake build` from `lean/` to check the complete published Lean library.
The version is fixed by [lean-toolchain](lean/lean-toolchain), and dependencies
are fixed by [lake-manifest.json](lean/lake-manifest.json).

Run `python scripts/update_progress.py` to regenerate the offline report.
For the complete local blueprint, use `python scripts/refresh_blueprint.py`,
then `python scripts/open_blueprint.py --prepared`. The
[local reading instructions](docs/publishing.md) describe the mdblueprint
dependency and explicit paths. Generated blueprint pages live outside the
source repository. [ABPTV.code-workspace](ABPTV.code-workspace) provides the
corresponding editor tasks.

## Shared foundations and attribution

ABPTV is maintained independently, with its own mathematical scope, review
decisions, and publication. It retains required sources and history from
[Langlandsproject/Langlands](https://github.com/Langlandsproject/Langlands).
Jia-Jun Ma's [realcoveringgroup](https://github.com/jiajunma/realcoveringgroup)
remains a pinned dependency for double covers, genuine representations, and
matrix groups. The [foundation assessment](docs/knowledge/reviews/abptv-realcoveringgroup-reuse.md)
documents the precise uses. Source revisions, licences, and attribution are
retained alongside external sources; independently maintaining ABPTV does not
require duplicating those definitions.
