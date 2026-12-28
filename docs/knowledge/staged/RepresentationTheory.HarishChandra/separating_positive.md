---
id: harish_chandra.separating_positive
title: A positive direction separating finitely many real weights
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.split_perturbation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.SeparatingPositive
  declarations:
  - Langlands.HarishChandra.Parabolic.separating_positive
---

# A positive direction separating finitely many real weights

**Lemma.** Let $`V`$ be a real vector space and let
$`(\gamma_i)_{i\in I}`$ and $`(\lambda_j)_{j\in J}`$ be finite
families in $`V^*`$. Suppose some $`o\in V`$ satisfies
$`\gamma_i(o)>0`$ for all $`i`$. There is a point $`x`$ satisfying
the same strict inequalities such that
$`\lambda_j(x)=\lambda_k(x)`$ implies $`\lambda_j=\lambda_k`$.

**Proof.** Avoid the nonzero differences of the $`\lambda_j`$
successively. Whenever the present point lies in the kernel of
a new difference, perturb along a vector on which that
difference is nonzero. A sufficiently small positive perturbation
retains all previous strict inequalities and nonvanishing
conditions. The induction is finite. $`\square`$
