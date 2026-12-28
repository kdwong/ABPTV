# ABPTV: unitary Shimura correspondences

A Lean formalization of Adams–Barbasch–Paul–Trapa–Vogan,
[*Unitary Shimura correspondences for split real groups*](https://doi.org/10.1090/S0894-0347-06-00530-3).
The goal is to formalize the whole paper, including its definitions,
proofs, and required foundations. The unitarity theorems **1.4 and 1.5**
are principal milestones within that goal.

[Paper blueprint](ABPTV.md) · [Progress](progress.html) · [Admitted results](docs/knowledge/paper/admissions.md) · [Source comparison](REDUCTION_PROGRESS.md) · [Local reading instructions](docs/publishing.md)

The [statement catalogue](MAIN_THEOREM_PRESERVATION.md) covers all 14 sections.
Of the 61 numbered entries, 56 have Lean declarations for the results in
their stated scope. Theorems 13.10 and 13.23 and Lemma 14.1 are assumed.
Conjectures 1.3 and 7.1 remain open. The [record of assumptions](docs/knowledge/paper/admissions.md)
also lists hypotheses of individual deductions.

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

## The algebraic library

The [Harish-Chandra library](lean/HarishChandra.md) can be built separately
with `lake build HarishChandra` from `lean/`. It contains the abelian category
of algebraic modules for a pair and its Serre subcategory of admissible
modules finitely generated over the enveloping algebra. The
[proofs](docs/knowledge/nodes/RepresentationTheory.HarishChandra/topics.md)
include the equivalence of rational representations and right comodules.
The [catalogue of formalized properties](lean/HarishChandra/README.md)
states the hypotheses and conclusions for modules, duality, infinitesimal
characters and induction. The [subject index](lean/LanglandsLean/RepresentationTheory/HarishChandra/README.md)
groups the Lean sources by topic.

## Scope of the proofs

We work with [algebraic Harish-Chandra modules](docs/knowledge/nodes/RepresentationTheory.HarishChandra/00_prerequisites/02_representations/harish_chandra_modules.md).
The complex reductive group $K$ may be disconnected. The differential
of its rational action is taken in the coordinate ring. The
[correspondence between rational representations and right comodules](ABPTV.md#algebraic-arguments-for-the-unitary-correspondence)
holds in arbitrary dimension and preserves the intertwining maps. For
normalized induction from a real group we specify the complexification
of the compact real form, retaining the kernel of the double cover.
Positivity refers to the compact real form and the real Lie algebra.

[Proposition 8.1](docs/knowledge/paper/08.md) assumes the real-parameter
comparison, the specified split realizations and Knapp’s induction
results (8.2)(a) and (8.3)(a). The deductions of (8.2)(b) and (8.3)(b)
share the argument for a product of simple factors.

[Theorem 1.4](docs/knowledge/paper/01.md) uses Theorem 13.24 and the
forward reduction of Section 8. The forward reduction remains a hypothesis
in that application. Theorem 1.5 uses the parametrization in Section 5,
Lemma 14.1, Theorem 14.2 and the orthogonal restriction comparison.
The proof of [Lemma 14.6](docs/knowledge/paper/14.md)
uses the general spherical bound and the stipulated reduction to real parameters.
Lemma 14.8 uses the adjoint of the product in (13.12) for a Hermitian
form invariant under the finite Weyl group. The argument includes
singular parameters and both genuine signs.

Independent supporting proofs cited in the blueprint remain available in
the [earlier edition](https://github.com/kdwong/ABPTV/tree/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean).
The blueprint distinguishes these references from the proofs in this edition.

## Build

```sh
cd lean
lake build
```

For offline reading, download [progress.html](progress.html) and open it in a browser.

Shared foundations come from [Langlands](https://github.com/Langlandsproject/Langlands)
and [Jia-Jun Ma's realcoveringgroup](https://github.com/jiajunma/realcoveringgroup).
