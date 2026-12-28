---
id: harish_chandra.polynomial_operators
title: Polynomial operators at infinity
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.spectral_line
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.PolynomialOperators
  declarations:
  - Langlands.HarishChandra.polynomialOperators
  - Langlands.HarishChandra.polynomialOperators.constant
  - Langlands.HarishChandra.polynomialOperators.variable_smul
  - Langlands.HarishChandra.polynomialOperators.coefficient
  - Langlands.HarishChandra.operatorsAtInfinity
  - Langlands.HarishChandra.operatorsAtInfinity.action
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Polynomial operators at infinity

**Definition.** A vector function $`v(t)`$ is weakly polynomial
if $`\ell(v(t))`$ is polynomial for each linear functional $`\ell`$.
Let $`\mathcal D(V)`$ consist of the families $`T(t)`$ carrying weakly
polynomial functions on the complex line with values in $`V`$ into
weakly polynomial functions. For a family $`\pi_z`$ of representations
on $`V`$, let $`\mathcal D_\infty(\pi)`$ be the subset of $`\mathcal D(V)`$
for which $`T(t)`$ preserves every $`\pi_{1/t}`$-submodule for $`t\ne0`$.

**Lemma.** Both sets are unital complex algebras under pointwise
operations. The first contains constant endomorphisms and all their
multiples by $`t`$. The matrix coefficients of each of its elements
are polynomial. Evaluation at each $`t`$ gives an action of the
multiplicative monoid of the second algebra.

**Proof.** The defining properties are preserved by addition,
scalar multiplication and composition. For a constant operator
compose the test form with that operator. For multiplication by $`t`$
use the fact that the coordinate is a polynomial. Apply the
definition to constant vector functions to obtain the assertion
about coefficients. Evaluation preserves products and the unit.
$`\square`$
