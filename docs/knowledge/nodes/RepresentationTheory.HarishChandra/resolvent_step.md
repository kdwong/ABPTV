---
id: harish_chandra.resolvent_step
title: The recursion and its values at a negative eigenvalue
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.resolvent_polynomial
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.ResolventPolynomial
  declarations:
  - Langlands.HarishChandra.Jacquet.resolvent_zero
  - Langlands.HarishChandra.Jacquet.resolvent_succ
  - Langlands.HarishChandra.Jacquet.resolvent_commute
  - Langlands.HarishChandra.Jacquet.resolvent_eigenvalue
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The recursion and its values at a negative eigenvalue

**Lemma.** The polynomials satisfy the recursion of the definition and commute with $`A`$. Suppose $`h\ge0`$, $`r\ge0`$ and $`\ell A=-r\ell`$. For $`m\ge1`$ and $`k\ge0`$,

$$
  \ell(P_{m,k}v)=a\ell(v),\qquad a\ge1+khr.
$$

**Proof.** Subtract the formulas for two consecutive partial sums to get the recursion. Commutation follows by induction on $`m`$. For the last assertion use induction on $`m`$ and then on $`k`$. At each step the scalar increases by $`hr`$ times the scalar at degree $`m-1`$ and index $`k+1`$, which is at least one. $`\square`$
