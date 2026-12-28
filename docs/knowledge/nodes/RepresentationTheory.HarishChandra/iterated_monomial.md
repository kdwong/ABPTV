---
id: harish_chandra.iterated_monomial
title: Growth of successive differentiations of a monomial
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.monomial_derivative
- harish_chandra.bounded_generators
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Asymptotics.IteratedMonomial
  declarations:
  - Langlands.HarishChandra.Jacquet.iterated_monomial
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Growth of successive differentiations of a monomial

**Lemma.** Under the assumptions of the first-order monomial estimate, let $`p`$ be bounded by one on all monomials in $`S`$. Let $`C\ge1`$. For every $`n\ge0`$ and every monomial $`w`$ of degree $`m`$ in $`S`$,

$$
 p(T^nw)\le ((m+nd+1)C)^n .
$$

**Proof.** Induct on $`n`$. For the induction step take $`q(f)=p(T^nf)`$. For monomials of degree at most $`m+d`$ the induction hypothesis gives $`q(f)\le ((m+(n+1)d+1)C)^n`$. Apply the single differentiation estimate and bound $`m+1`$ by $`m+(n+1)d+1`$. $`\square`$
