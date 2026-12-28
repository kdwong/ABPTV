---
id: harish_chandra.cokernel_induction
title: Strict exponents on a quotient of normalized induction
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.evaluation_submodule
- harish_chandra.weight_filtration
- harish_chandra.normalized_induction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.CokernelInduction
  declarations:
  - Langlands.HarishChandra.Parabolic.Splitting.evaluate_range
  - Langlands.HarishChandra.Parabolic.Splitting.quotient_exponent
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Strict exponents on a quotient of normalized induction

**Proposition.** Let $`Y=I_P(E,\nu)`$ be normalized induction for a split parabolic pair and an irreducible inducing module $`E`$. Write $`\varepsilon:Y\to E`$ for evaluation. Every nonzero morphism $`f:X\to Y`$ has $`\varepsilon f`$ surjective.

Let $`q:Y\to Z`$ be a surjective morphism with $`qf=0`$. For a set of infinitesimal operators $`\mathfrak u`$ and a grading element $`a\in\mathfrak p`$, suppose the [[node:harish_chandra.weight_filtration|filtration condition]] for $`Y`$ with $`U=\ker\varepsilon`$ holds for real parts in $`S\subset(-\infty,b)`$. Then each exponent of the $`\mathfrak u`$-torsion dual of $`Z`$ at $`a`$ has real part below $`b`$.

**Proof.** Inflation and the twist preserve irreducibility since the Levi projection is surjective. The image of $`f`$ is a nonzero submodule. Apply [[node:harish_chandra.evaluation_submodule|surjectivity of evaluation]] to this image. The kernel of evaluation is $`a`$-stable by infinitesimal equivariance. The conclusion follows from the quotient assertion of the filtration proposition. $`\square`$
