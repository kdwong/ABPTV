---
id: harish_chandra.split_levi_involution
title: A criterion for a split summand in a minimal Levi pair
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.split_levi
- harish_chandra.restrict_cartan
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.SplitLeviInvolution
  declarations:
  - Langlands.HarishChandra.Parabolic.split_levi_involution
---

# A criterion for a split summand in a minimal Levi pair

**Lemma.** Let $`(\mathfrak m,C)`$ be a Harish-Chandra pair.
Suppose $`\phi`$ is an involution of $`\mathfrak m`$ with fixed
algebra $`\mathfrak c`$. Suppose the family $`(Y_i)_{i\in I}`$
consists of central elements fixed by $`C`$, and its image is
the $`-1`$ eigenspace of $`\phi`$. Then the pair and the family
satisfy the split Levi conditions.

**Proof.** Every $`X\in\mathfrak m`$ has fixed and anti-invariant
parts $`(X+\phi X)/2`$ and $`(X-\phi X)/2`$. The former belongs
to $`\mathfrak c`$ and the latter equals some $`Y_i`$.
The composite of the first projection with any linear left
inverse to the embedding of $`\mathfrak c`$ is a linear
retraction that annihilates all $`Y_i`$. $`\square`$
