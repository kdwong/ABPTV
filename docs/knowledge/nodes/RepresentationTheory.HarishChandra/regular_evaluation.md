---
id: harish_chandra.regular_evaluation
title: Regularity detected by compact translates of evaluation
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.regular_values
- harish_chandra.finite_multiplicity
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.RegularEvaluation
  declarations:
  - Langlands.HarishChandra.regular_of_separating
  - Langlands.HarishChandra.regular_of_evaluation
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Regularity detected by compact translates of evaluation

**Proposition.** Suppose the vectors $`v_z`$ lie in a single finite-dimensional subspace of a complex vector space $`W`$. Let $`w\in W`$. If the regular value of $`\ell(v_z)`$ at $`x`$ is $`\ell(w)`$ for a separating family of functionals $`\ell`$, this holds for every $`\ell\in W^*`$.

In particular, let $`A_z`$ and $`B`$ be compact intertwiners from a rational compact representation $`V`$ to an admissible compact representation $`W`$ for a reductive compact algebraic group. Let $`q:W\to E`$ have separating compact translates. To prove regular specialization of $`A_z`$ to $`B`$ on all coefficients, it suffices to prove it for $`\ell(q A_z v)`$ with specialized value $`\ell(q Bv)`$, for all $`v\in V`$ and $`\ell\in E^*`$.

**Proof.** Enlarge the finite-dimensional subspace to contain $`w`$. The restrictions of the separating family span its dual. Use linearity of [[node:harish_chandra.regular_values|regular values]]. For the second assertion, the vectors $`A_zv`$ lie in a fixed finite-dimensional space by [[node:harish_chandra.finite_multiplicity|finite multiplicity]]. Apply the first assertion with functionals $`\ell q\tau(k)`$, where $`\tau`$ is the compact action on $`W`$. Equivariance replaces $`v`$ by its $`k`$-translate. $`\square`$
