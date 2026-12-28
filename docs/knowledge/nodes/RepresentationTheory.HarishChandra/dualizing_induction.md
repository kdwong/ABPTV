---
id: harish_chandra.dualizing_induction
title: Opposite parabolics and the dualizing automorphism
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.dualizing_transport
- harish_chandra.ordinary_head
- harish_chandra.parabolic_transport
- harish_chandra.dualizing_image
- harish_chandra.comparison_induction
- harish_chandra.compact_restriction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.DualizingInduction
  declarations:
  - Langlands.HarishChandra.Parabolic.dualizing_induction
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Opposite parabolics and the dualizing automorphism

**Theorem.** Retain the hypotheses and notation of
[[node:harish_chandra.ordinary_head|the ordinary quotient theorem]],
including finite generation of $`V`$. Let $`P'`$ be another parabolic
with the same Levi. Suppose an automorphism $`c`$ of the ambient
pair carries $`P'`$ to $`P`$, with the compatibility of
[[node:harish_chandra.parabolic_transport|transport of induction]].
Suppose it changes $`\nu`$ to $`-\nu`$, carries $`E^\vee`$ to $`E`$ on the
Levi, and satisfies

$$
 J\simeq (J^\vee)^c
$$

for every irreducible admissible ambient module $`J`$.

There exists a morphism $`T:I_P(E,\nu)\to I_{P'}(E,\nu)`$ whose
kernel is the greatest proper submodule of the source. Its image
is an irreducible Harish-Chandra module contained in every nonzero
submodule of the target. Every morphism from source to target is
a unique scalar multiple of $`T`$.

**Proof.** The source is admissible by compact restriction.
Its finite dual is monoform by the ordinary exponent argument.
The algebraic duality for normalized induction and transport give

$$
 V^\vee\simeq I_P(E^\vee,-\nu),\qquad
 (V^\vee)^c\simeq I_{P'}(E,\nu).
$$

Apply [[node:harish_chandra.dualizing_image|the dualizing image
theorem]]. $`\square`$

In the Langlands application $`P'=\bar P`$. For groups of real points
of connected reductive algebraic groups, see
[Adams, Theorem 1.2, Corollary 1.4 and the proof of Lemma 3.7](https://math.umd.edu/~jda/preprints/realchevalley.pdf#page=2).
The dualizing property is an external hypothesis. The conclusion
specifies the line of maps and the actual image, without fixing a
Haar measure.
