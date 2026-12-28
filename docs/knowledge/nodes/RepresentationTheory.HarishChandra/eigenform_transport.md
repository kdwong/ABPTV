---
id: harish_chandra.eigenform_transport
title: Pullback under a change of realization
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_pullback
- harish_chandra.intertwiner_transport
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.EigenformTransport
  declarations:
  - Langlands.HarishChandra.Jacquet.pullback_of_surjective
  - Langlands.HarishChandra.Jacquet.pullback_smul
  - Langlands.HarishChandra.Jacquet.pullback_transport
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Pullback under a change of realization

**Proposition.** Fix a nilradical, a grading and an ordinary transpose weight. Pullback on the associated eigenforms is injective for a surjection. If $`T:V\to W`$ induces an injection by pullback, so do $`cT`$ and $`c b T a^{-1}`$ for any $`c\in\mathbb C^\times`$ and isomorphisms of representations $`a:V\to V'`$ and $`b:W\to W'`$.

**Proof.** A functional on a quotient is determined by its pullback. The equality $`f(cT)=g(cT)`$ implies $`f(Tv)=g(Tv)`$ for every $`v`$ by linearity and $`c\ne0`$. Now use [[node:harish_chandra.jacquet_pullback|composition of pullbacks]] twice. $`\square`$
