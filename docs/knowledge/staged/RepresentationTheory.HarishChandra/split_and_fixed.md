---
id: harish_chandra.split_and_fixed
title: The fixed algebra and the negative part of the centralizer
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.positive_part
- harish_chandra.positive_brackets
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.SplitAndFixed
  declarations:
  - Langlands.HarishChandra.Parabolic.vanishing_positive_component
  - Langlands.HarishChandra.Parabolic.split_and_fixed
---

# The fixed algebra and the negative part of the centralizer

**Lemma.** Let $`\theta`$ be a Lie algebra involution, $`\theta H=-H`$, and let $`X=A+Y+U`$, where $`[H,A]=0`$, $`\theta A=-A`$, $`Y\in\mathfrak n_H`$ and $`\theta U=U`$. If $`[H,X-\theta X]=0`$, then $`Y=0`$. In particular, if $`\theta X=X`$, then $`X=U`$. If $`\theta X=-X`$ and $`[H,X]=0`$, then $`X=A`$.

**Proof.** The vector $`Y-\theta Y=X-\theta X-2A`$ centralizes $`H`$. Since $`Y`$ belongs to the positive part and $`\theta Y`$ to the negative part, directness of the three spectral summands gives $`Y=0`$. The assertions then follow by comparing the two $`\theta`$-eigenspaces. $`\square`$
