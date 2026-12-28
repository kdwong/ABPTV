---
id: harish_chandra.positive_difference
title: Nonnegative moments on a sum of eigenspaces
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.symmetric_difference
- harish_chandra.casimir_moments
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.PositiveDifference
  declarations:
  - Langlands.HarishChandra.Casimir.sum_nonnegative
  - Langlands.HarishChandra.Casimir.moment_positivity
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Nonnegative moments on a sum of eigenspaces

**Lemma.** Suppose the operator $`B`$ of the difference formula satisfies the symmetry hypotheses. Let $`F`$ be a finite sum of eigenvectors with distinct nonnegative eigenvalues $`r`$. The quadratic form $`\langle v,Bv\rangle`$ is nonnegative on the span of these eigenvectors for the sum of the scalar products on the components.

**Proof.** For $`v=\sum_r c_r v_r`$, orthogonality gives $`\langle v,Bv\rangle=\sum_r r c_r^2\Vert v_r\Vert^2\ge0`$. $`\square`$

**Proposition.** For the same $`F`$ put $`G=BF`$. For all real $`x,y`$ one has

$$
 0\le \langle F,G\rangle x^2+2\Vert G\Vert^2xy+\langle G,BG\rangle y^2 .
$$

**Proof.** Apply the lemma to $`v=xF+yG`$. Symmetry gives $`\langle F,BG\rangle=\langle G,G\rangle`$. $`\square`$
