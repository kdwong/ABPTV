---
id: harish_chandra.positive_translates
title: A finite space contained in the sum of its positive translates
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.polynomial_translation
- harish_chandra.common_eigenform
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Filtrations.PositiveTranslates
  declarations:
  - Langlands.HarishChandra.Osborne.positive_translates
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A finite space contained in the sum of its positive translates

**Lemma.** Let $`T`$ be the transpose of translation by one
on $`\mathbb C[X]`$ and let $`S\subseteq\mathbb C[X]^*`$ be
finite dimensional. If $`S\subseteq\sum_{n\ge1} T^n S`$,
then $`S=0`$.

**Proof.** There is an integer $`b\ge0`$ such that the sum for
$`1\le n\le b+1`$ already contains $`S`$. Set
$`U=\sum_{n=0}^b T^n S`$. Then $`U\subseteq TU`$, so equality
holds by finite dimensionality. A nonzero $`U`$ would give
an eigenvector of $`T`$, contrary to the polynomial translation
lemma. $`\square`$
