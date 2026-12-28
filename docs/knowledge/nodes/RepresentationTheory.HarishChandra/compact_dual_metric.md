---
id: harish_chandra.compact_dual_metric
title: An invariant positive scalar product on the real dual
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.dual_real_path
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactDualMetric
  declarations:
  - Langlands.HarishChandra.Jacquet.CompactRealForm.dual_metric
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# An invariant positive scalar product on the real dual

**Lemma.** Let $`\rho`$ be a finite-dimensional rational representation of $`K`$ on $`V`$ and $`K_0`$ a compact real form. There is a positive definite symmetric real bilinear form on $`V^*_{\mathbb R}`$ invariant under all transposes of $`\rho(k)`$ for $`k\in K_0`$.

**Proof.** Choose a real basis $`(v_i)`$ and use the probability Haar measure to set

$$
 B(x,y)=\int_{K_0}\sum_i x(\rho(k)v_i)y(\rho(k)v_i)\thinspace dk .
$$

The integrand is continuous. Symmetry and bilinearity follow from the formula, and left invariance gives the transpose identity. For $`x\ne 0`$ the nonnegative integrand for $`B(x,x)`$ is strictly positive at the identity, hence has positive integral. $`\square`$
