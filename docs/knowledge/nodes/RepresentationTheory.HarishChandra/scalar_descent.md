---
id: harish_chandra.scalar_descent
title: Scalar descent for a reduced algebra in characteristic zero
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses: []
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.ScalarDescent
  declarations:
  - Langlands.HarishChandra.Orbit.scalar_of_nilpotent_difference
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Scalar descent for a reduced algebra in characteristic zero

**Lemma.** Let $`F`$ be a field of characteristic zero and let
$`B`$ be a reduced commutative $`F`$-algebra. If
$`x\otimes1-1\otimes x`$ is nilpotent in $`B\otimes_F B`$, then
$`x`$ is a scalar.

**Proof.** The tensor square of $`F[x]`$ injects into that of $`B`$.
Thus any two homomorphisms from $`F[x]`$ to an algebraic closure
of $`F`$ agree on $`x`$. If $`x`$ were transcendental, we could send
it to zero and one. Hence $`x`$ is integral and its minimal monic
polynomial has just one distinct root $`c`$. Over the algebraic
closure the polynomial is $`(X-c)^n`$ for $`n>0`$. Its next coefficient
is $`-nc`$, so $`c`$ belongs to $`F`$. Now $`(x-c)^n=0`$ and $`B`$ is
reduced. $`\square`$
