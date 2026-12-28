---
id: harish_chandra.regular_adjacent
title: The adjacent operator in a common compact realization
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.induced_specialization
- harish_chandra.compact_frobenius
- harish_chandra.eigenform_transport
- harish_chandra.induction_exact
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.RegularAdjacent
  declarations:
  - Langlands.HarishChandra.Parabolic.regular_adjacent
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The adjacent operator in a common compact realization

**Theorem.** Let $`V_z,W_z`$ be full compact realizations of normalized induction of $`E_z,F_z`$ for a common parabolic with the same outer character. Assume the compact actions are fixed, the target is admissible and the infinitesimal Iwasawa sum holds. Let $`e,q`$ be the compact evaluations. Let $`U:E_x\to F_x`$ be a regular specialization. Suppose the canonical induced morphism $`I(U)`$ induces an injection on the ordinary eigenforms by pullback. Then there exists a regular specialization $`T:V_x\to W_x`$ with $`qT=Ue`$ which induces an injection on the same ordinary eigenforms by pullback.

**Proof.** By [[node:harish_chandra.compact_frobenius|the compact comparison isomorphisms]], the two realizations at $`x`$ are equivalent to the canonical inductions by isomorphisms preserving evaluation. Transport $`I(U)`$ along their inverses. The transported map has the prescribed evaluation by [[node:harish_chandra.induction_exact|functoriality]]. It is a regular specialization by uniqueness in [[node:harish_chandra.induced_specialization|the induction theorem]], and injectivity follows by [[node:harish_chandra.eigenform_transport|transport of pullback]]. $`\square`$
