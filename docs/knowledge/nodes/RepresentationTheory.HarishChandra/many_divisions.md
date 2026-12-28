---
id: harish_chandra.many_divisions
title: Polynomial torsion from divisibility at uncountably many scalars
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jacquet_polynomial
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Specialization.ManyDivisions
  declarations:
  - Langlands.HarishChandra.Jacquet.independent_divisions
  - Langlands.HarishChandra.Jacquet.torsion_of_divisions
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Polynomial torsion from divisibility at uncountably many scalars

**Lemma.** Let $`T`$ be an endomorphism of a complex vector space $`W`$. Suppose $`v`$ is killed by no nonzero polynomial in $`T`$. For distinct $`z_i\in\mathbb C`$, any vectors $`w_i`$ satisfying $`(T-z_i)w_i=v`$ are linearly independent. If $`W`$ is countably spanned and $`v\in(T-z)W`$ for uncountably many $`z`$, there exists a nonzero polynomial $`p`$ with $`p(T)v=0`$.

**Proof.** Given a finite linear relation $`\sum_i c_iw_i=0`$, apply $`\prod_i(T-z_i)`$. The polynomial $`\sum_i c_i\prod_{j\ne i}(X-z_j)`$ kills $`v`$ and must vanish identically. Evaluation at $`z_i`$ gives $`c_i=0`$. A linearly independent family in a countably spanned space is countable, which proves the second assertion. $`\square`$
