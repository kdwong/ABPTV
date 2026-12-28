---
id: harish_chandra.ordinary_galleries
title: Irreducible long image and all increasing factorizations
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.standard_galleries
- harish_chandra.compact_ordinary
- harish_chandra.opposite_induction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.OrdinaryGalleries
  declarations:
  - Langlands.HarishChandra.Parabolic.ordinary_galleries
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Irreducible long image and all increasing factorizations

**Theorem.** Retain the hypotheses on the parabolics, common compact realization, grading line, wall forms and decompositions in stages in the parabolic factorization theorem. For the two extreme parabolics impose the ordinary exponent criterion and its dual, including the scalar action of the grading element on the inducing representation, and suppose that the first canonical induction is finitely generated. Then a normalized system exists. Its long operator spans the entire Hom space. The kernel is the greatest proper submodule and the image is the least nonzero submodule of the opposite induction. The first induction and this irreducible image are Harish-Chandra modules. Each simple quotient identifies uniquely with the image compatibly with the two quotient maps.

**Proof.** The theorem on opposite inductions gives a nonzero morphism. Transport it to the compact realization and apply the ordinary exponent criterion to obtain the two extremal submodules and uniqueness of the line. The parabolic factorization theorem gives the normalized system. Apply the same criterion to its nonzero long operator. $`\square`$
