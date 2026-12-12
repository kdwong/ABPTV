# ABPTV: unitary Shimura correspondences

A Lean formalization of Adams–Barbasch–Paul–Trapa–Vogan,
[*Unitary Shimura correspondences for split real groups*](https://doi.org/10.1090/S0894-0347-06-00530-3).
The goal is to formalize the whole paper, including its definitions,
proofs, and required foundations. The unitarity theorems **1.4 and 1.5**
are principal milestones within that goal.

[Paper blueprint](ABPTV.md) · [Progress](progress.html) · [Admitted results](docs/knowledge/paper/admissions.md) · [Local reading instructions](docs/publishing.md)

The local edition of 12 December 2026 incorporates the compact proofs in the main project. Lean verification of this edition is pending. The reduction figures refer to the experimental revision recorded in the [compact source checkpoint](PROPOSITION81_CHECKPOINT.md).

## Milestones

<!-- BEGIN ABPTV MILESTONES -->

- [x] **M0** One Lean project and a blueprint following the paper.
- [x] **M1** Lemmas 3.5, 4.5, 4.8, 4.11, and 4.18–4.20.
- [x] **M2** Covering Cartans and pseudospherical representations (§§2–5).
- [x] **M3** Associated linear groups and reduction to real infinitesimal character (§§6, 8).
- [x] **M4** Petite compact types and Weyl-group representations (§§9–12).
- [x] **M5** Intertwining operators and positivity (§13; relative to the admitted results).
- [x] **M6** The unitarity correspondences: Theorems 1.4–1.5 and §14 (relative to the admitted results).

<!-- END ABPTV MILESTONES -->

The checklist and offline report record the formalization as of
23 November 2026. Lemma 14.8 and Corollary 14.12 are proved under the
agreed hypotheses. The required long-form symmetry and rank-one comparison
are derived from Section 13. Theorem 14.2 uses the proved metaplectic
bound, signed normalization and a sufficiently large auxiliary rank;
its auxiliary Section 14 admissions are Facts 1–2. The precise original
forms and parameter domains are recorded with the numbered results.

Theorems 1.4 and 1.5 passed a joint focused Lean check. Theorem 1.4 uses
Theorem 13.24 and the admitted forward Section 8 reduction. Theorem 1.5 uses
Theorem 14.2 with the admitted same-rank identification of Lemma 14.1.
Lemma 14.6 follows from the proved general spherical FPP theorem and
the admitted Section 8 reduction. M6 is complete relative to the listed
admitted results, including Lemma 14.1.
See the [verification record](docs/knowledge/reviews/theorems-1-4-and-1-5-verification-2026-11-22.json)
for Theorems 1.4 and 1.5, the
[spherical FPP and Lemma 14.6 verification](docs/knowledge/reviews/spherical-fpp-lemma-14-6-verification-2026-11-23.json),
and the [record of admissions](docs/knowledge/paper/admissions.md).

Lemmas 4.19–4.20 use the algebraic $(\mathfrak g,K)$-module formulation.

## Build

```sh
cd lean
lake build
```

For offline reading, download [progress.html](progress.html) and open it in a browser.

Shared foundations come from [Langlands](https://github.com/Langlandsproject/Langlands)
and [Jia-Jun Ma's realcoveringgroup](https://github.com/jiajunma/realcoveringgroup).
