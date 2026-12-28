---
id: harish_chandra.evaluation_eigenform
title: The ordinary exponent supplied by evaluation
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_evaluation
- harish_chandra.jacquet_eigenforms
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.EvaluationEigenform
  declarations:
  - Langlands.HarishChandra.Parabolic.Splitting.evaluation_eigenform
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The ordinary exponent supplied by evaluation

**Proposition.** Let $`I`$ be normalized induction of a compatible module $`E`$ with character $`\nu`$ for a split parabolic pair. Assume that $`\nu`$ is invariant under the Levi compact group and vanishes on its Lie algebra. Write $`t`$ for the section of the Levi projection $`r`$ and $`d`$ for the infinitesimal action on $`E`$. Suppose $`d(a)=\omega\thinspace1_E`$ for $`a`$ in the Levi algebra. Let $`i:\mathfrak u\to\mathfrak p`$ be a Lie homomorphism such that the coinvariants of the twisted inducing module by $`\mathfrak u`$ are nonzero. Then the ordinary eigenforms of $`I`$ for $`\mathfrak u`$ and $`t(a)`$ at the weight

$$
\chi=\nu(a)+\rho_{\mathfrak p}(t(a))+\omega
$$

form a nonzero subspace. Here $`\rho_{\mathfrak p}`$ is the half trace on $`\ker r`$.

**Proof.** Choose a nonzero linear functional on the inducing coinvariants. Its pullback by [[node:harish_chandra.jacquet_evaluation|surjective evaluation]] is nonzero. Infinitesimal equivariance of evaluation gives both the vanishing on $`\mathfrak u I`$ and the stated eigenvalue. $`\square`$
