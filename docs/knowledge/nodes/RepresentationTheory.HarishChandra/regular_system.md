---
id: harish_chandra.regular_system
title: Regular solutions of a separating linear system
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.regular_values
- harish_chandra.rational_linear_system
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Specialization.RegularSystem
  declarations:
  - Langlands.HarishChandra.regular_system
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Regular solutions of a separating linear system

Let $`E`$ be finite-dimensional over $`\mathbb C`$. Let
$`\ell_i(z)\in E^*`$ be a family indexed by an arbitrary set $`I`$, with
$`\ell_i(z)(v)`$ in the algebra $`R`$ for every $`v\in E`$.
Suppose the forms $`\ell_i(x)`$ separate points of $`E`$.

**Lemma.** Suppose that $`\ell_i(z)(v_z)=b_i(z)`$ for all $`z\in S`$
and $`i\in I`$, and that each $`b_i`$ has a
[[node:harish_chandra.regular_values|regular value]] at $`x`$.
Then $`f(v_z)`$ has a regular value at $`x`$ for each $`f\in E^*`$.

**Proof.** Clear a denominator nonzero at $`x`$ in each individual
equation. The resulting system still separates points at $`x`$.
Apply [[node:harish_chandra.rational_linear_system|elimination with nonvanishing pivots]]
with scalar function $`1`$ to the functional $`f`$. Its denominator is
nonzero at $`x`$, so division gives the asserted value. $`\square`$
