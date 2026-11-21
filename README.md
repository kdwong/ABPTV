# ABPTV: unitary Shimura correspondences

A Lean formalization of Adams–Barbasch–Paul–Trapa–Vogan,
[*Unitary Shimura correspondences for split real groups*](https://doi.org/10.1090/S0894-0347-06-00530-3).
The goal is to formalize the whole paper, including its definitions,
proofs, and required foundations. The unitarity theorems **1.4 and 1.5**
are principal milestones within that goal.

[Paper blueprint](ABPTV.md) · [Progress](progress.html) · [Admitted results](docs/knowledge/paper/admissions.md) · [Local reading instructions](docs/publishing.md)

## Milestones

<!-- BEGIN ABPTV MILESTONES -->

- [x] **M0** One Lean project and a blueprint following the paper.
- [x] **M1** Lemmas 3.5, 4.5, 4.8, 4.11, and 4.18–4.20.
- [x] **M2** Covering Cartans and pseudospherical representations (§§2–5).
- [x] **M3** Associated linear groups and reduction to real infinitesimal character (§§6, 8).
- [x] **M4** Petite compact types and Weyl-group representations (§§9–12).
- [x] **M5** Intertwining operators and positivity (§13; relative to the admitted results).
- [ ] **M6** The unitarity correspondences: Theorems 1.4–1.5 and §14.

<!-- END ABPTV MILESTONES -->

The checklist and offline report record the formalization as of
21 November 2026. Proposition 12.11 has passed its focused verification
in the permanent sources: all 100 tracked statements are verified,
including construction of the original Table 6. Its final axiom reports
contain only the standard Lean axioms.
Lemmas 10.9 and 13.7 have been verified in full. Proposition 8.1 has
been verified under the stated induction hypotheses and with the
prescribed split realizations supplied as data.
Whole-project verification of the current sources and the proofs of
Theorems 1.4 and 1.5 remain outstanding. The full-project compilation is
deferred at the user's request. Proofs using admitted results retain that
qualification in the report and in the [record of admissions](docs/knowledge/paper/admissions.md).

Lemmas 4.19–4.20 use the algebraic $(\mathfrak g,K)$-module formulation.

## Build

```sh
cd lean
lake build
```

For offline reading, download [progress.html](progress.html) and open it in a browser.

Shared foundations come from [Langlands](https://github.com/Langlandsproject/Langlands)
and [Jia-Jun Ma's realcoveringgroup](https://github.com/jiajunma/realcoveringgroup).
