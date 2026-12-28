---
id: harish_chandra.extremal_coefficient
title: The regular relative invariant from an extremal pair
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.extremal_pair
- harish_chandra.iwasawa_differential
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.ExtremalPair
  declarations:
  - Langlands.HarishChandra.Jacquet.ExtremalPair.coefficient
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The regular relative invariant from an extremal pair

**Proposition.** Suppose $`a`$ has the specified Iwasawa expansion with $`Y=a`$, coefficients $`b,c`$, and $`X_i`$ has the expansion with $`Y=0`$, coefficients $`b_i,C_i`$. For any extremal pair there is $`d\in\mathbb C[K]`$ with

$$
 d(1)=1,\qquad D_c d=-b_\eta d,\qquad D_{C_i}d=t_i d
$$

for regular functions $`t_i`$ and a weight $`\eta`$ whose components have strictly positive real part.

**Proof.** Take $`d(k)=l(\rho_W(k^{-1})w)`$. The grading operator shifted by its weight kills $`w`$. The Iwasawa formula therefore gives the second equation. If $`X_iw=\gamma_i w`$, the same formula gives the third equation with $`t_i=\gamma_i-(b_i)_\eta`$. $`\square`$
