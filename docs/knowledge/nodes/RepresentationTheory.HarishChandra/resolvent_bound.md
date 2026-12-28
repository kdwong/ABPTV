---
id: harish_chandra.resolvent_bound
title: A seminorm estimate for the truncated resolvent
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.resolvent_step
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.ResolventBound
  declarations:
  - Langlands.HarishChandra.Jacquet.resolvent_difference
  - Langlands.HarishChandra.Jacquet.resolvent_bound
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A seminorm estimate for the truncated resolvent

**Proposition.** Let $`V`$ be a complex vector space, $`p`$ a seminorm on $`V`$, $`A`$ an endomorphism, and $`h\ge0`$. Write $`P_{m,k}`$ for the degree $`m`$ truncation of $`(1+hA)^{-k}`$. Then

$$
 p((P_{m+1,k}-P_{m,k})v)\le 2^{m+1+k}h^{m+1}p(A^{m+1}v).
$$

If $`p(x)\le p(x+hAx)`$ for every $`x`$, then

$$
 p(P_{m,k}v)\le p(v)+2^{m+k+1}h^{m+1}p(A^{m+1}v).
$$

**Proof.** For the first assertion, induct on $`m`$ and then on $`k`$. The difference at $`k=0`$ is zero. Increasing $`k`$ by one adds $`-h`$ times the difference at degree $`m-1`$ and power $`k+1`$ applied to $`Av`$, with the identity in place of the latter difference for $`m=0`$. Each term is bounded by half the new majorant. For the second assertion the case $`m=0`$ is immediate. For $`m\ge1`$ use

$$
 (1+hA)P_{m,k+1}=P_{m,k}+h(P_{m,k+1}-P_{m-1,k+1})A.
$$

The first assertion and induction on $`k`$ give the result. $`\square`$
