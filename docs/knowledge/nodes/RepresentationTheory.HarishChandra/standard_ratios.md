---
id: harish_chandra.standard_ratios
title: Rational coefficient ratios at a reducible standard module
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.extremal_projection
- harish_chandra.projected_equations
- harish_chandra.finite_projection
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.StandardRatios
  declarations:
  - Langlands.HarishChandra.standard_ratios
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Rational coefficient ratios at a reducible standard module

Let two families of actions on the same admissible compact
module have polynomial coefficients for every word. At a
specified parameter $`x`$ suppose that a morphism $`T`$ spans
the space of morphisms, has greatest proper kernel and least
nonzero image. Choose $`u,f`$ with $`f(Tu)\ne0`$. For any family
$`T_z`$ of simultaneous intertwiners with $`T_x=T`$ and any $`v,g`$,
there exist polynomials $`p,q`$ with $`p(x)\ne0`$ such that

$$
 p(z)g(T_z v)=q(z)f(T_z u).
$$

This holds in any finite number of parameters, without a
simplicity assumption on the two modules at $`x`$.

**Proof.** Take a finite sum of compact isotypic components
containing $`u,v`$. Project all words in each of the two actions
to that sum. The projected morphisms satisfy the resulting
linear equations because the projection commutes with compact
intertwiners. At $`x`$ one coefficient separates their solutions
by the projection lemma. Apply the finite system theorem.
$`\square`$
