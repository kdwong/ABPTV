---
id: harish_chandra.orbit_denominator
title: One denominator for all translates
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.generic_fibre
- harish_chandra.orbital_differential
- harish_chandra.regular_functions
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.OrbitDenominator
  - LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.TranslateDenominator
  declarations:
  - Langlands.HarishChandra.Orbit.function_denominator
  - Langlands.HarishChandra.Orbit.finite_denominator
  - Langlands.HarishChandra.Orbit.translate_denominator
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# One denominator for all translates

**Proposition.** Let $`K`$ be a complex affine group, $`A`$ a
subalgebra of its regular functions, and $`f`$ a regular function.
Suppose that whenever two elements of $`K`$ have the same values
on $`A`$, their values on every right translate of $`f`$ agree.
For each minimal prime $`\mathfrak p`$ of $`A`$ there is $`d\in A`$
outside $`\mathfrak p`$ with $`d\thinspace f(\thinspace\cdot\thinspace k)\in A`$ for all $`k\in K`$.
Here $`f(\thinspace\cdot\thinspace k)`$ means the function $`x\mapsto f(xk)`$.

**Proof.** Identify $`A`$ with its inverse image in the coordinate
algebra using separation of points by regular functions.
The generic fibre proposition supplies a denominator for each
individual translate. The right translates of $`f`$ span a finite
dimensional space, so finitely many of them span the same space.
Take the product of the denominators for these translates.
It stays outside $`\mathfrak p`$ by primality. $`\square`$
