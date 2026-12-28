---
id: harish_chandra.integral_split_pairs
title: Finite paired directions of an integral split grading
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.positive_part
- harish_chandra.positive_brackets
- harish_chandra.iwasawa_grading
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.IntegralSplitPairs
  declarations:
  - Langlands.HarishChandra.Osborne.integral_split_pairs
  - Langlands.HarishChandra.Osborne.split_orthogonal_radical
---

# Finite paired directions of an integral split grading

**Lemma.** Let $`\theta`$ be a Lie algebra involution with fixed algebra $`\mathfrak k`$, and let $`H`$ satisfy $`\theta H=-H`$. Suppose the positive real eigenvalues of $`\mathrm{ad}H`$ are integers. Its positive subspace has a finite spanning set of elements $`X`$ with

$$
 [H,X]=nX,\qquad [\theta X,H]=n\theta X,\qquad X+\theta X\in\mathfrak k,\qquad n\in\mathbb Z_{>0}.
$$

Moreover any element $`A`$ commuting with $`H`$ is Killing orthogonal to the positive subspace.

**Proof.** Choose a finite spanning subset of the union of the positive eigenspaces. Apply $`\theta`$ to the eigenvalue equation and use the involution identity. Finally if $`[H,X]=rX`$ with $`r>0`$, then $`r\kappa(A,X)=\kappa([A,H],X)=0`$. Extend by linearity. $`\square`$
