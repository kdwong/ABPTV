---
id: harish_chandra.lowest_lift
title: A lower weight in the completion
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.lowest_polynomials
- harish_chandra.lowest_exponent
- harish_chandra.jacquet_lifting
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.LowestLift
  declarations:
  - Langlands.HarishChandra.Jacquet.lift_eigenvector
  - Langlands.HarishChandra.Jacquet.lower_weight_of_eigenform
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A lower weight in the completion

**Theorem.** Assume the grading is algebraic on ordinary coinvariants and the generating weights of $`\mathfrak n`$ belong to a finite set of positive real numbers. A nonzero eigenform at $`\chi`$ on ordinary coinvariants implies a nonzero eigenvector of the completion at some $`\eta\in\chi-\mathbb R_{\ge0}`$.

**Proof.** Choose a lowest ordinary eigenvector of weight $`\eta`$, represented by $`v`$, and the normalized polynomials $`b_k`$ for this weight. Then $`b_k(A)v-v`$ belongs to $`\mathfrak n V`$. For $`j\ge k`$, the product $`b_j(A)b_k(A)v`$ is congruent to both $`b_j(A)v`$ and $`b_k(A)v`$ modulo $`\mathfrak n^k V`$. This gives compatible components. Each is an eigenvector modulo the indicated power by applying $`b_k(A)`$ to $`(A-\eta)v`$. The first component is the given nonzero vector. $`\square`$
