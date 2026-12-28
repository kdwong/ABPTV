---
id: harish_chandra.regular_denominator
title: A common polynomial controlling the normalizing coefficient
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.regular_vectors
- harish_chandra.regular_values
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Normalization.RegularDenominator
  declarations:
  - Langlands.HarishChandra.normalizing_denominator
  - Langlands.HarishChandra.regular_ratio
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A common polynomial controlling the normalizing coefficient

Suppose the nonzero vectors $`u_z`$ for $`z\in S`$ belong to a
common finite-dimensional space. Suppose for each linear form
$`f`$ there are polynomials $`p,q`$ satisfying
$`p(z) f(u_z)=q(z)c(z)`$ on $`S`$, with $`p(x)\ne0`$.
There is one polynomial $`d`$ with $`d(x)\ne0`$ vanishing on
every zero of $`c`$ in $`S`$. If $`x\in S`$ and $`c(x)\ne0`$, the
normalized coefficients $`c(x) f(u_z)/c(z)`$ have regular
value $`f(u_x)`$ at $`x`$.

**Proof.** Multiply the denominators for a finite set of
coordinates. At a zero of $`c`$ at least one coordinate
is nonzero, so the product vanishes. In the equation for a
normalized coefficient multiply both sides by that product,
so that the equality holds on the full set. $`\square`$
