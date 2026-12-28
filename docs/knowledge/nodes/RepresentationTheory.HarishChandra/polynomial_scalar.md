---
id: harish_chandra.polynomial_scalar
title: A polynomial family which is generically scalar
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.line_value
- harish_chandra.simple_parameter
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Specialization.PolynomialScalar
  declarations:
  - Langlands.HarishChandra.scalar_polynomial_family
  - Langlands.HarishChandra.scalar_simple_line
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A polynomial family which is generically scalar

**Proposition.** Let $`V`$ be a complex vector space and let $`T_z`$, $`z\in\mathbf C`$, be a family of endomorphisms whose matrix coefficients against the full algebraic dual are polynomial. If $`T_z`$ is scalar on an infinite set of parameters, it is scalar everywhere. In particular this applies to a family of endomorphisms of a fixed admissible compact representation endowed with compatible infinitesimal actions $`\sigma_z`$ that are irreducible jointly with the compact action outside a countable set.

**Proof.** The zero vector space is immediate. Otherwise choose $`v\in V`$ and $`\ell\in V^*`$ with $`\ell(v)=1`$. For all $`w\in V`$ and $`f\in V^*`$ the polynomial $`f(T_z w)-\ell(T_zv)f(w)`$ vanishes on the given infinite set. Hence it is zero and $`T_z=\ell(T_zv)\mathrm{id}`$. For the last assertion use Schur's lemma for admissible pair modules at each simple parameter. $`\square`$
