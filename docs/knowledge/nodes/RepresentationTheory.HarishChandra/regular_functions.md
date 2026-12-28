---
id: harish_chandra.regular_functions
title: Regular functions with vector values and their translates
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- unitary_shimura.harish_chandra_modules
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.RegularFunctions
  declarations:
  - Langlands.HarishChandra.regularFunctions.postcompose
  - Langlands.HarishChandra.regularFunctions.right
  - Langlands.HarishChandra.regularFunctions
  - Langlands.HarishChandra.regularFunctions.translate
  - Langlands.HarishChandra.regularFunctions.rational
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Regular functions with vector values and their translates

**Definition.** For an affine algebraic group $`K`$ over $`\mathbb C`$
and a complex vector space $`E`$, write $`\mathcal O(K,E)`$ for the space
of functions $`f\colon K\to E`$ whose values span a finite-dimensional
subspace and such that $`\lambda\circ f`$ is regular for each
$`\lambda\in E^*`$. A finite basis of the span of the values identifies
these with finite sums of regular scalar functions times fixed vectors.

**Proposition.** If $`f\in\mathcal O(K,E)`$, the function
$`x\mapsto(k\mapsto f(kx))`$ belongs to $`\mathcal O(K,\mathrm{Map}(K,E))`$.
In particular a representation is rational if its orbit maps become
regular after composition with an injective linear map.

**Proof.** Choose coordinates on a finite-dimensional space containing
all the values of $`f`$ and extend the coordinate functionals to $`E`$.
By the basis expansion and linearity it suffices to treat $`f(k)=a(k)v`$.
If $`\Delta a=\sum_i p_i\otimes q_i`$, then

$$
 f(kx)=\sum_i q_i(x)\thinspace p_i(k)v.
$$

The right side is a finite linear combination of fixed functions of
$`k`$ with regular coefficients in $`x`$. For the last assertion take a
linear left inverse of the injection. Postcomposition by a linear map
preserves both the finiteness and the coefficient condition. The span
of an orbit is invariant, giving local finiteness. $`\square`$
