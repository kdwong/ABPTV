---
id: harish_chandra.nonzero_contragredient
title: Faithfulness of the finite contragredient
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.hom_contragredient
- harish_chandra.dual_separation
- harish_chandra.intertwiner_transport
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Duality.NonzeroContragredient
  declarations:
  - Langlands.HarishChandra.Hom.contragredient_ne_zero
  - Langlands.HarishChandra.transport_nonzero
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Faithfulness of the finite contragredient

**Lemma.** For every nonzero morphism $`T:V\to W`$ of pair modules, the finite transpose $`T^\vee:W^\vee\to V^\vee`$ is nonzero. Transport by isomorphisms and multiplication by a nonzero scalar preserve nonvanishing.

**Proof.** Choose $`v`$ with $`Tv\ne0`$. Complete reducibility of rational $`K`$-modules gives $`f\in W^\vee`$ with $`f(Tv)\ne0`$. Thus $`(T^\vee f)(v)\ne0`$. The last assertion follows by applying the inverse isomorphisms and dividing by the scalar. $`\square`$
