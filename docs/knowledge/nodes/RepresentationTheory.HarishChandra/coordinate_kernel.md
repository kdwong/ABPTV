---
id: harish_chandra.coordinate_kernel
title: Generation of the kernel of evaluation by centered coordinates
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_generation
- harish_chandra.compact_symbols
- harish_chandra.symbol_algebra
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.CoordinateKernel
  declarations:
  - Langlands.HarishChandra.Parabolic.multiply_modulo
  - Langlands.HarishChandra.Parabolic.coordinate_kernel
  - Langlands.HarishChandra.Parabolic.quadratic_kernel
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Generation of the kernel of evaluation by centered coordinates

**Proposition.** Let $`V`$ be a rational compact realization with
surjective evaluation $`q:V\to E`$ separating translates and a
completely reducible action of $`H`$. Suppose multiplication by
centered functions $`C_X`$ is given by operators $`L_X`$ and
$`\mathbb C[C_X]`$ contains every invariant regular function. Then

$$
 \ker q=\sum_X L_X V.
$$

If $`C_Y`$ belongs to the span of $`C_X C_Z b`$ for
$`b\in\mathbb C[C_X]`$, then $`L_YV\subseteq\sum_X L_X(\ker q)`$.

**Proof.** In any subspace $`B`$ containing the $`L_X V`$, polynomial
multiplication by $`b`$ differs from multiplication by $`b(1)`$ by
an operator with image in $`B`$. This follows by induction on
polynomials, writing $`bc-b(1)c(1)=(b-b(1))c+b(1)(c-c(1))`$.
Choose an $`H`$-equivariant linear section $`s`$ of evaluation.
For $`v\in\ker q`$ expand $`\rho(k^{-1})s(q\rho(k)v)`$ into
invariant regular functions times constant vectors, as in
[[node:harish_chandra.compact_generation]]. Every coefficient
vanishes at $`1`$, and the sum after multiplication in $`V`$ is $`v`$.
Thus $`v\in B`$. The reverse inclusion follows from $`C_X(1)=0`$.
For the last assertion apply the indicated identity of functions
to each section. Every factor $`L_Z`$ has image in $`\ker q`$,
and equality of all compact values implies equality in $`V`$.
$`\square`$
