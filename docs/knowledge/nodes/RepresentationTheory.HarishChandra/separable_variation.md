---
id: harish_chandra.separable_variation
title: Quadratic vanishing for a separable conjugacy class
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.polynomial_variation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.SeparableVariation
  declarations:
  - Langlands.HarishChandra.Orbit.separable_variation
  - Langlands.HarishChandra.Orbit.semisimple_variation
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Quadratic vanishing for a separable conjugacy class

Let $`T`$ and $`A`$ satisfy the coordinate hypotheses of the preceding
lemma. Suppose a separable polynomial $`p`$ satisfies $`p(T(k))=0`$
for all $`k`$ and $`p(A)=0`$.

**Proposition.** For every linear form $`f`$ satisfying
$`f(YA)=f(AY)`$ one has $`f(T-A)\in I^2`$. In particular, if $`A`$ is a
semisimple endomorphism of a finite dimensional complex vector
space, $`T(k)`$ is conjugate to $`A`$, and $`C`$ commutes with $`A`$,
then $`\mathrm{tr}(C(T-A))\in I^2`$.

**Proof.** Choose $`u,q`$ with $`up+qp'=1`$. The functional
$`Y\mapsto f(q(A)Y)`$ satisfies the same cyclic identity.
The variation lemma gives the assertion because $`q(A)p'(A)=1`$.
For the last statement take the minimal polynomial, which is
separable by semisimplicity in characteristic zero. Trace cyclicity
and $`AC=CA`$ give the required identity. $`\square`$
