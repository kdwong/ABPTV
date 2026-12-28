---
id: harish_chandra.has_multiple
title: Scalar multiples with cancellable denominators
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.preserves_divisibility
- harish_chandra.regular_values
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Specialization.HasMultiple
  declarations:
  - Langlands.HarishChandra.HasMultiple
  - Langlands.HarishChandra.HasMultiple.congr
  - Langlands.HarishChandra.HasMultiple.zero
  - Langlands.HarishChandra.HasMultiple.add
  - Langlands.HarishChandra.HasMultiple.mul
  - Langlands.HarishChandra.HasMultiple.sum
  - Langlands.HarishChandra.HasMultiple.one_of_constant
  - Langlands.HarishChandra.HasRegularValue.hasMultiple
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Scalar multiples with cancellable denominators

**Definition.** Given an algebra $`R`$ of functions, $`p\in R`$, a point $`x`$, and a subset $`S`$, write $`F\in M(m)`$ if $`dF=mb`$ on $`S`$ where $`b\in R`$ and $`d`$ preserves divisibility by $`p`$ at $`x`$.

**Proposition.** Membership depends only on values on $`S`$. Each $`M(m)`$ is closed under finite sums, and products from $`M(m),M(n)`$ belong to $`M(mn)`$. Regular functions at $`x`$ belong to $`M(1)`$. If $`S`$ determines polynomial identities and $`1\in M(p)`$, then $`p(x)\ne0`$.

**Proof.** Clear denominators by multiplication, using closure of cancellable denominators under products. A denominator nonzero at $`x`$ is cancellable. For the last assertion the relation $`d=pb`$ on $`S`$ holds identically. Cancellation gives $`a\cdot 1=pc`$ with $`a(x)\ne0`$, as required. $`\square`$
