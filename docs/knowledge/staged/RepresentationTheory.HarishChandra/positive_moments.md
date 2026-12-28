---
id: harish_chandra.positive_moments
title: A nonnegative function with nonincreasing moments
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.positive_bump
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.PositiveMoments
  declarations:
  - Langlands.HarishChandra.Jacquet.positive_moments
---

# A nonnegative function with nonincreasing moments

**Lemma.** Let $`\mu`$ be a finite Borel measure on a compact
space $`U`$, positive on every nonempty open set. Let $`w:U\to \mathbb R_{\ge0}`$ be continuous. If

$$
\int_U w^{n+1}\thinspace d\mu\le\int_U w^n\thinspace d\mu
\qquad(n\ge 0),
$$

then $`w\le1`$ everywhere.

**Proof.** Let $`d=\max(w-1,0)`$. If $`d`$ is positive at any point
then $`\int_U d\thinspace d\mu>0`$. Bernoulli's inequality and
nonnegativity give $`n d\le w^n`$ for every integer $`n\ge0`$.
Consequently $`n\int_U d\thinspace d\mu\le\mu(U)`$ for every $`n`$, which
contradicts the Archimedean property. $`\square`$
