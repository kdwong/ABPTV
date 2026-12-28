---
id: harish_chandra.compact_eigen_average
title: A compact finite functional detecting bounded eigenspaces
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.uniform_mean_test
- harish_chandra.test_vector
- harish_chandra.compact_positive
- harish_chandra.restricted_laplacian
- harish_chandra.finite_averages
- harish_chandra.inverse_differential
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactEigenAverage
  declarations:
  - Langlands.HarishChandra.Casimir.compact_eigen_average
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A compact finite functional detecting bounded eigenspaces

**Lemma.** Let $`V`$ be an algebraic pair module with compact real form. For every $`\ell\in V^*`$ and every $`b\in\mathbb R`$ there is a compact finite functional $`F`$ on $`V`$ such that whenever $`W`$ is a finite-dimensional compact submodule of scalar Casimir $`c\le b`$, the vanishing of $`F`$ on $`W`$ implies the vanishing of $`\ell`$ on $`W`$.

**Proof.** Apply the lemma on common regular averages with $`B=1+\sqrt{\max(b,0)}`$. Take

$$
 F(v)=\int_{K_0} h(k)\ell(\rho(k^{-1})v)\thinspace dk .
$$

The translates of $`h`$ span a finite-dimensional space, so $`F`$ is compact finite. Suppose $`\ell`$ is nonzero on $`W`$. Use the positive invariant form on the real dual of $`W`$ and the test vector lemma. Differentiating the inverse coefficient in the compact direction $`z_j`$ gives $`-\ell(d\rho(z_j)\rho(k^{-1})v)`$. The two bounds of the lemma on common regular averages hold, so $`F(v)\ne0`$. $`\square`$
