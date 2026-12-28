---
id: harish_chandra.monoform_long
title: One vanishing theorem and a monoform opposite induction
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.opposite_induction
- harish_chandra.proper_maps
- harish_chandra.monoform_socle
- harish_chandra.long_comparison
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.MonoformLong
  declarations:
  - Langlands.HarishChandra.Parabolic.monoform_long
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# One vanishing theorem and a monoform opposite induction

**Proposition.** Let $`V=I_P(E,\nu)`$ and $`O=I_{\bar P}(E,\nu)`$ be
opposite normalized inductions of an irreducible admissible module.
Assume the grading line conditions of
[[node:harish_chandra.opposite_induction]], that $`V`$ is a
Harish-Chandra module, that every map from a proper submodule of
$`V`$ to $`O`$ vanishes, and that $`O`$ is monoform. There exists a
nonzero intertwiner $`T:V\to O`$. Its kernel is the greatest proper
submodule of $`V`$, its image is the least nonzero submodule of
$`O`$, and $`\mathrm{Hom}(V,O)=\mathbb CT`$.

**Proof.** Existence follows from
[[node:harish_chandra.opposite_induction]]. Every proper submodule
is killed by restriction. The quotient by the kernel is therefore
simple. By [[node:harish_chandra.monoform_socle]] the image is
contained in every nonzero submodule. For any nonzero $`U:V\to O`$
the same argument gives the same kernel and image. Hence $`U`$
differs from $`T`$ by an automorphism of this simple Harish-Chandra
module, necessarily a scalar. $`\square`$
