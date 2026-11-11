# ABPTV: unitary Shimura correspondences

A Lean formalization of Adams–Barbasch–Paul–Trapa–Vogan,
[*Unitary Shimura correspondences for split real groups*](https://doi.org/10.1090/S0894-0347-06-00530-3).
The main goals are the unitarity theorems **1.4 and 1.5**.

[Paper blueprint](ABPTV.md) · [Progress](progress.html) · [Local reading instructions](docs/publishing.md)

## Milestones

<!-- BEGIN ABPTV MILESTONES -->

- [x] **M0** One Lean project and a blueprint following the paper.
- [x] **M1** Lemmas 3.5, 4.5, 4.8, 4.11, and 4.18–4.20.
- [ ] **M2** Covering Cartans and pseudospherical representations (§§2–5).
- [ ] **M3** Associated linear groups and reduction to real infinitesimal character (§§6, 8).
- [ ] **M4** Petite compact types and Weyl-group representations (§§9–12).
- [ ] **M5** Intertwining operators and positivity (§13).
- [ ] **M6** The unitarity correspondences: Theorems 1.4–1.5 and §14.

<!-- END ABPTV MILESTONES -->

Lemmas 4.19–4.20 use the algebraic $(\mathfrak g,K)$-module formulation.
The progress page gives the precise status of every numbered result.

## Build

```sh
cd lean
lake build
```

For offline reading, download [progress.html](progress.html) and open it in a browser.

Shared foundations come from [Langlands](https://github.com/Langlandsproject/Langlands)
and [Jia-Jun Ma's realcoveringgroup](https://github.com/jiajunma/realcoveringgroup).
