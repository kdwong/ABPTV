---
id: harish_chandra.filtered_weight
title: Weight shifts in a subquotient
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.torsion_decomposition
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Filtrations.FilteredWeight
  declarations:
  - Langlands.HarishChandra.Jacquet.filtered_weight
  - Langlands.HarishChandra.Jacquet.torsion_image
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Weight shifts in a subquotient

**Proposition.** Let $`B`$ act on $`W`$ with invariant subspace $`U`$, let $`C`$ act on $`T`$ with invariant subspace $`S`$, and let $`j:T\to W`$ be linear. Suppose $`Bjv-jCv-\delta jv\in U`$ for $`v\in S`$. Then for $`\mu\in\mathbb C`$ and every $`k\ge0`$,

$$
 (B-(\mu+\delta))^k jv-j(C-\mu)^k v\in U
 \qquad(v\in S).
$$

In particular let $`S`$ be the nilradical torsion in $`E^*`$ and $`C=-H^t`$ for an operator normalizing the nilradical span. Suppose this span and the first coinvariants are finite-dimensional. If every generalized weight $`\mu`$ on $`S`$ satisfies $`\mathrm{Re}(\mu+\delta)<r`$, then $`jS`$ lies in the span of the lifts of generalized weight vectors modulo $`U`$ with real part below $`r`$.

**Proof.** The first assertion follows by induction using stability of $`U`$ under $`B`$ and stability of $`S`$ under $`C`$. For the second, decompose the elements of $`S`$ into generalized weight vectors and apply the formula to each term with $`k`$ sufficiently large. $`\square`$
