---
id: harish_chandra.submodule_eigenform
title: An ordinary eigenform on every module mapping to an induction
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.evaluation_submodule
- harish_chandra.parabolic_covariance
- harish_chandra.jacquet_eigenforms
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.SubmoduleEigenform
  declarations:
  - Langlands.HarishChandra.Parabolic.Splitting.submodule_eigenform
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# An ordinary eigenform on every module mapping to an induction

Let $`P`$ be a split parabolic with grading $`a`$, normalized
inducing character $`\nu`$ and irreducible inducing module $`E`$
on which $`a`$ acts by $`\omega`$. If a module admits a nonzero
morphism to $`I_P(E,\nu)`$ then it has a nonzero ordinary
eigenform at $`\nu(a)+\rho_P(a)+\omega`$ for $`a`$ on its
$`\mathfrak n`$-coinvariants.

**Proof.** Evaluation maps the nonzero image onto $`E`$.
Compose the given morphism with evaluation and a nonzero
linear form on $`E`$. The resulting functional is nonzero,
kills the nilradical and has the required eigenvalue by
the normalization of induction. $`\square`$
