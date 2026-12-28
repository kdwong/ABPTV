---
id: harish_chandra.hom_contragredient
title: Contragredience on simultaneous morphisms
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.pair_category
- harish_chandra.compact_lift
- harish_chandra.tensor_dual
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Duality.DualMorphism
  declarations:
  - Langlands.HarishChandra.Hom.contragredient
  - Langlands.HarishChandra.Hom.contragredient_apply
  - Langlands.HarishChandra.Hom.contragredient_injective
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Contragredience on simultaneous morphisms

**Definition.** For a morphism $`f:X\to Y`$ of algebraic pair modules
the finite transpose $`f^\vee:Y^\vee\to X^\vee`$ sends $`\ell`$ to
$`\ell\circ f`$.

**Lemma.** This is a simultaneous morphism. If $`f`$ is surjective,
$`f^\vee`$ is injective.

**Proof.** The ordinary transpose commutes with the contragredient
action of $`K`$, hence carries every finite-dimensional $`K`$-stable
space to another such space. For the infinitesimal action one has
$`\ell(f(Xv))=\ell(Xf(v))`$, and both contragredient actions have
the same minus sign. If $`f`$ is onto, vanishing on its image is
vanishing on all of $`Y`$. $`\square`$
