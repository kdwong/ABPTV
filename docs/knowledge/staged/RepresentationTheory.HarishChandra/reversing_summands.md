---
id: harish_chandra.reversing_summands
title: The sign involution of a direct sum
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.three_signs
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.ReversingSummands
  declarations:
  - Langlands.HarishChandra.Parabolic.reversing_summands
---

# The sign involution of a direct sum

**Lemma.** Let $`V=K\oplus L`$ be a direct sum of complex vector spaces.
There is a linear involution $`\theta`$ acting on $`K`$ and $`L`$ by $`1`$
and $`-1`$, respectively. Every endomorphism $`D`$ satisfying
$`D(K)\subseteq L`$ and $`D(L)\subseteq K`$ also satisfies
$`\theta D=-D\theta`$.

**Proof.** Let $`\pi`$ be the projection to $`L`$ along $`K`$. The map
$`\theta=1-2\pi`$ has the required signs. Its square is the identity
on the two summands. The anticommutation relation holds separately
on each of the two summands. $`\square`$
