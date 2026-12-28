---
id: harish_chandra.integral_cartan_difference
title: An integral grading in the negative eigenspace of the Cartan involution
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.dominant_integral_height
- harish_chandra.ambient_cartan_weights
- harish_chandra.real_cartan_eigenvalue
- harish_chandra.integral_positive_change
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.IntegralCartanDifference
  declarations:
  - Langlands.HarishChandra.Jacquet.integral_cartan_difference
---

# An integral grading in the negative eigenspace of the Cartan involution

**Proposition.** Let $`j\colon\mathfrak s\hookrightarrow\mathfrak g`$ embed a complex semisimple Lie algebra with centralizing complementary summand and let $`\mathfrak t`$ be a Cartan subalgebra of $`\mathfrak s`$. Suppose that $`\theta`$ preserves $`j\mathfrak t`$ and negates $`jH`$ for some $`H\in\mathfrak t`$ with real root values that is dominant for an absolute base. Assume that $`jU-\theta(jU)`$ centralizes the centralizer of $`jH`$ for every $`U\in\mathfrak t`$. Then there is a $`\Lambda\in\mathfrak t`$ such that

$$
 T=j\Lambda-\theta(j\Lambda),\qquad
 \mathfrak n_T=\mathfrak n_{jH},
$$

and all positive real eigenvalues of $`\mathrm{ad}T`$ are positive integers.

**Proof.** Choose $`\Lambda`$ as in the preceding height lemma. Use a basis of simultaneous Cartan weight vectors. If $`X`$ has nonzero eigenvalue $`r`$ for $`jH`$, then $`\theta X`$ is a simultaneous weight vector with eigenvalue $`-r`$ at $`jH`$. Their eigenvalues for $`j\Lambda`$ are integers $`m,n`$ of opposite signs, with $`m`$ of the sign of $`r`$. The eigenvalue of $`X`$ for $`T`$ is $`m-n`$. When $`r=0`$ this eigenvalue is zero by the centralizer assumption. The positive grading comparison lemma applies. $`\square`$
