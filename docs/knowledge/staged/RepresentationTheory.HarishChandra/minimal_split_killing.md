---
id: harish_chandra.minimal_split_killing
title: Nondegeneracy on the split part of the minimal Levi
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.split_family
- harish_chandra.split_levi
- harish_chandra.derived_killing
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.MinimalSplitKilling
  declarations:
  - Langlands.HarishChandra.Parabolic.split_span_value
  - Langlands.HarishChandra.Parabolic.minimal_split_family
  - Langlands.HarishChandra.Parabolic.minimal_split_separation
---

# Nondegeneracy on the split part of the minimal Levi

**Lemma.** Suppose $`\mathfrak g`$ is reductive. Let $`\mathfrak a`$ be the split summand of the minimal Levi, spanned by $`Y_y`$, with image in $`\mathfrak g'`$ orthogonal to $`\mathfrak k`$. Suppose the radical is contained in $`[Y_0,\mathfrak p]`$ for some $`Y_0\in\mathfrak a`$. The inclusion of $`\mathfrak a`$ is a split family. The Killing form $`\kappa_G`$ restricted to $`\mathfrak a`$ is nondegenerate.

**Proof.** The compact projection annihilates every $`Y_y`$, hence their span. Decomposing an element of the span into a compact term and a split element and applying this projection shows that it equals a single $`Y_y`$. Centrality, invariance and compact orthogonality hold on the spanning elements and extend by linearity. Suppose $`T\in\mathfrak a`$ is orthogonal to all $`Y_y`$. It is orthogonal to the compact Levi and therefore to all of the Levi. Invariance and $`[T,Y_0]=0`$ give orthogonality to the radical. The Iwasawa sum gives orthogonality to all of $`\mathfrak g`$. The image of $`T`$ is derived, hence vanishes by reductivity. The Levi inclusion is injective. $`\square`$
