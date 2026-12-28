---
id: harish_chandra.transpose_skew
title: Differentiation of a real invariant scalar product
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.dual_real_path
- harish_chandra.compact_dual_metric
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RealForms.TransposeSkew
  declarations:
  - Langlands.HarishChandra.Jacquet.transpose_skew
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Differentiation of a real invariant scalar product

**Lemma.** Let $`V`$ be a finite-dimensional real vector space and let $`A(t)`$ be linear maps on $`V`$ with $`A(0)=1`$. If all scalar coefficients $`x(A(t)v)`$ have derivative $`x(Dv)`$ at zero and $`B`$ is a real inner product on $`V^*`$ invariant under $`A(t)^*`$, then

$$
 B(x,D^*y)=-B(D^*x,y).
$$

**Proof.** Expand $`A(t)^*x`$ in the basis dual to a fixed basis $`(v_j)`$ of $`V`$. The coefficient at $`j`$ has derivative $`x(Dv_j)`$, so the derivative of $`A(t)^*x`$ is $`D^*x`$. Apply the product rule to the constant function $`B(A(t)^*x,A(t)^*y)`$. $`\square`$
