---
id: harish_chandra.split_compact_generation
title: Generation by the compact algebra and the split subspace
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.positive_part
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.SplitCompactGeneration
  declarations:
  - Langlands.HarishChandra.Jacquet.split_compact_generation
  - Langlands.HarishChandra.Jacquet.commute_on_split_compact
---

# Generation by the compact algebra and the split subspace

**Lemma.** Let $`\theta`$ be a complex linear Lie algebra involution of $`\mathfrak g`$. Fix a subset $`S`$ containing an element $`H`$ with $`\theta H=-H`$. Suppose that

$$
 \mathfrak g=\mathrm{span}_{\mathbb C} S+\mathfrak n_H+\mathfrak g^\theta,
 \qquad \mathfrak n_H=\sum_{r>0}\ker(\mathrm{ad}\thinspace H-r).
$$

Any complex subspace containing $`S`$ and $`\mathfrak g^\theta`$ and stable under $`\mathrm{ad}\thinspace H`$ is all of $`\mathfrak g`$. In particular, a conjugate-linear bracket preserving map and a complex linear bracket preserving map commute if their composites agree on $`S`$ and a spanning set of $`\mathfrak g^\theta`$.

**Proof.** If $`[H,X]=rX`$ with $`r>0`$, then $`X+\theta X`$ belongs to the fixed algebra and $`[H,X+\theta X]=r(X-\theta X)`$. Hence the subspace contains $`X`$. For the last assertion, apply the first part to the kernel of the difference of the two composites. This kernel is a complex subspace and bracket preserving maps agree on brackets of elements on which they agree. $`\square`$
