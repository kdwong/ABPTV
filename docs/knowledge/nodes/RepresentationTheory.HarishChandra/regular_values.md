---
id: harish_chandra.regular_values
title: Values of rational functions at a specialization
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.rational_linear_system
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Specialization.RegularValues
  declarations:
  - Langlands.HarishChandra.HasRegularValue
  - Langlands.HarishChandra.HasRegularValue.of_mem
  - Langlands.HarishChandra.HasRegularValue.congr
  - Langlands.HarishChandra.HasRegularValue.unique
  - Langlands.HarishChandra.HasRegularValue.add
  - Langlands.HarishChandra.HasRegularValue.mul
  - Langlands.HarishChandra.HasRegularValue.const
  - Langlands.HarishChandra.HasRegularValue.sum
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Values of rational functions at a specialization

Let $`R`$ be a complex subalgebra of the scalar functions on a set
$`\Omega`$, let $`S\subset\Omega`$, and let $`x\in\Omega`$.

**Definition.** A scalar function $`f`$ has regular value $`a`$ at $`x`$
relative to $`S`$ if there exist $`p,q\in R`$ such that $`p(x)\ne0`$,
$`pf=q`$ on $`S`$, and $`p(x)a=q(x)`$.

**Lemma.** A function in $`R`$ has its ordinary value. The property
depends only on the restriction to $`S`$. It is preserved by sums,
products and multiplication by constants, with the corresponding
operations on values. If every element of $`R`$ vanishing on $`S`$
vanishes at $`x`$, a regular value at $`x`$ is unique.

**Proof.** Take $`p=1`$ for a function in $`R`$. Equality on $`S`$ preserves
the defining relation. For a sum or product use the product of the
two denominators, and apply induction for finite sums.
For two pairs $`p,q`$ and $`p',q'`$ for the same function,
$`q p'-q'p`$ vanishes on $`S`$, hence at $`x`$. Cancellation of
$`p(x)p'(x)`$ proves uniqueness. $`\square`$
