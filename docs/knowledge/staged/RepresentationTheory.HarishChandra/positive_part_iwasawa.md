---
id: harish_chandra.positive_part_iwasawa
title: A positive radical determined by an Iwasawa sum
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
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.PositivePartIwasawa
  declarations:
  - Langlands.HarishChandra.Parabolic.positive_part_of_sum
---

# A positive radical determined by an Iwasawa sum

**Lemma.** Write $`N(H)`$ for the span of the eigenvectors of
$`\mathrm{ad}H`$ with strictly positive real eigenvalues.
Let $`\theta`$ be a complex linear Lie automorphism with
$`\theta H=-H`$. Let $`U\subseteq N(H)`$ be a linear subspace
such that each $`X`$ admits an expression
$`X=Y+A+B`$ with $`Y\in U`$, $`[H,A]=0`$, $`\theta A=-A`$
and $`\theta B=B`$. Then $`U=N(H)`$.

**Proof.** Let $`X\in N(H)`$, and put $`T=X-Y`$. We have
$`T\in N(H)`$ and $`T-2A=\theta T\in N(-H)`$.
Independence of the positive, zero and negative eigenspaces
forces $`T=0`$. Hence $`X=Y\in U`$. $`\square`$
