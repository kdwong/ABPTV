# Formalization blueprint for unitary Shimura correspondences

The blueprint follows the numbered results of ABPTV. Each entry gives the
statement, its mathematical proof or a reference for a cited calculation,
and the Lean verification of the indicated steps. A Lean reference to a
specialization or a conditional assertion retains its stated hypotheses.
The [supporting results](docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/topics.md)
include the prerequisite constructions and the formalization status of each entry.

| Section | Numbered results |
| --- | --- |
| 1 | [Introduction and principal theorems](docs/knowledge/paper/01.md) |
| 2 | [Representations of covers of abelian groups](docs/knowledge/paper/02.md) |
| 3 | [The centre of the covering Cartan](docs/knowledge/paper/03.md) |
| 4 | [Pseudospherical principal series](docs/knowledge/paper/04.md) |
| 5 | [Pseudospherical representations of nonlinear groups](docs/knowledge/paper/05.md) |
| 6 | [The associated linear group](docs/knowledge/paper/06.md) |
| 7 | [The conjectural correspondence](docs/knowledge/paper/07.md) |
| 8 | [Reduction to real infinitesimal character](docs/knowledge/paper/08.md) |
| 9 | [Petite representations of the Weyl group](docs/knowledge/paper/09.md) |
| 10 | [Action of the Weyl group](docs/knowledge/paper/10.md) |
| 11 | [Petite compact types in the simply laced case](docs/knowledge/paper/11.md) |
| 12 | [Petite compact types for classical groups](docs/knowledge/paper/12.md) |
| 13 | [Intertwining operator methods](docs/knowledge/paper/13.md) |
| 14 | [The metaplectic–orthogonal correspondence](docs/knowledge/paper/14.md) |

The goal is to formalize the whole paper, including the required foundations.
Theorems 1.4 and 1.5 are principal milestones. The source is J. Adams, D. Barbasch,
A. Paul, P. Trapa, and D. A. Vogan, Jr., *Unitary Shimura correspondences
for split real groups*, J. Amer. Math. Soc. **20** (2007), 701--751,
[DOI](https://doi.org/10.1090/S0894-0347-06-00530-3).

The [record of admitted results](docs/knowledge/paper/admissions.md) and
the [offline report](progress.html) list the admitted results and their
direct applications. Complete proofs using an admission are labelled
“Proved in Lean (with admitted result)”. The report also distinguishes
formalized definitions, unfinished proofs, assertions not yet formalized,
and conjectures for every numbered entry. It lists the direct mathematical
prerequisites of each entry and links to the corresponding status and formal
sources. Theorems 1.4 and 1.5 are proved relative to their recorded
admissions. Lemmas 4.18–4.20 appear together in Section 4.
See [README.md](README.md) for the project organization and build instructions.

The [assessment of 12 November 2026](docs/knowledge/reviews/abptv-project-review-2026-11-12.md)
records the mathematical scope and outstanding verification obligations at that date.
