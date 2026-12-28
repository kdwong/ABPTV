---
id: harish_chandra.compact_split_reality
title: Commutation of real conjugation with the Cartan involution and compact real action
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.split_compact_generation
- harish_chandra.compact_real_span
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CompactSplitReality
  declarations:
  - Langlands.HarishChandra.Jacquet.CompactRealForm.compact_split_reality
---

# Commutation of real conjugation with the Cartan involution and compact real action

**Lemma.** Let $`\theta`$ be a complex linear Lie algebra involution whose fixed algebra is the compact algebra. Let $`S`$ be a subset of its negative eigenspace containing $`H`$ such that $`\mathfrak g`$ is the sum of the complex span of $`S`$, the positive part for $`H`$, and the compact algebra. Let $`\sigma`$ be a conjugate-linear Lie algebra involution fixing $`S`$, its translates by the compact real group, and the real compact infinitesimal directions, which span the compact algebra over $`\mathbb C`$. Then $`\sigma`$ commutes with $`\theta`$ and with every adjoint action of the compact real group.

**Proof.** The first commutation holds on each compact infinitesimal direction and on $`S`$ by the two eigenvalue conditions. For the second, the compact real group preserves the real span of the compact infinitesimal directions, and the translates of $`S`$ are real by assumption. The generation lemma gives both commutations on $`\mathfrak g`$. $`\square`$
