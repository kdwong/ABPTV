---
id: harish_chandra.determinant_projection
title: Subspace and quotient matrices of an endomorphism
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.determinant_trace
- harish_chandra.alternating_trace
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.DeterminantProjection
  declarations:
  - Langlands.HarishChandra.projected_coordinates
  - Langlands.HarishChandra.projected_matrix
  - Langlands.HarishChandra.projected_subspace
  - Langlands.HarishChandra.projected_zero_diagonal
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Subspace and quotient matrices of an endomorphism

**Lemma.** Let $`p:V\to\mathbb C^n`$ map $`v_i`$ to the $`i`$th
coordinate vector and write $`S=\mathrm{span}\lbrace v_i\rbrace`$.
Let $`A\in\mathrm{End}V`$. If $`A`$ preserves $`\ker p`$,
its matrix on $`V/\ker p`$ has entries $`p(Av_j)_i`$.
If $`A`$ preserves $`S`$ the same matrix describes $`A|_S`$.
Suppose $`B`$ preserves $`\ker p`$, $`Bv_i=b_iv_i`$, and
$`BA-AB=tA`$ with $`t\ne0`$. Then each $`p(Av_i)_i=0`$.

**Proof.** Set $`s(x)=\sum_j p(x)_jv_j`$. Then $`p(s(x))=p(x)`$
by the coordinate identities, and $`s(x)=x`$ on $`S`$ by linearity.
In the first case $`p(Ax)=p(As(x))`$. In the second case apply
$`s`$ to $`Av_i`$. For the last assertion, the first identity for
$`B`$ gives $`p(Bx)_i=b_i p(x)_i`$. Applying $`p(-)_i`$ to
$`(BA-AB)v_i`$ gives $`tp(Av_i)_i=0`$. $`\square`$
