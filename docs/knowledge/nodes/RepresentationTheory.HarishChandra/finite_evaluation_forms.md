---
id: harish_chandra.finite_evaluation_forms
title: Coordinates on a finite-dimensional evaluation quotient
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.finite_separating_space
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.FiniteEvaluationForms
  declarations:
  - Langlands.HarishChandra.Casimir.finite_evaluation_forms
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Coordinates on a finite-dimensional evaluation quotient

**Proposition.** Let $`V`$ be a vector space over a field $`F`$, $`L`$ a finite-codimensional subspace, and $`Y_i`$ endomorphisms preserving $`L`$. There exist finitely many $`F`$-linear forms $`q_m`$ on $`V`$ and constants $`e_{iml}`$ such that the common kernel of the forms is $`L`$ and

$$
 q_m(Y_i v)=\sum_l e_{iml}q_l(v) .
$$

**Proof.** Choose a basis of $`L^\perp\subseteq V^*`$, which is finite dimensional by finite codimension. Its common kernel is $`L`$ by algebraic dual separation. Precomposition with each $`Y_i`$ preserves $`L^\perp`$, so expansion in this basis gives the equations. $`\square`$
