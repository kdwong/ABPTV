---
id: harish_chandra.invariant_coefficient
title: Left-invariant derivations on coefficients of rational representations
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- linear_algebraic_groups.lie_algebra_of_algebraic_group
- unitary_shimura.harish_chandra_modules
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.MatrixCoefficients.InvariantCoefficient
  declarations:
  - Langlands.HarishChandra.Orbit.invariant_value
  - Langlands.HarishChandra.Orbit.invariant_coefficient
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Left-invariant derivations on coefficients of rational representations

**Lemma.** Suppose $`\rho`$ is a rational representation of an affine group and $`Y`$ a left-invariant derivation on its coordinate ring. If $`a(k)=f(\rho(k)v)`$ and $`d\rho(Y)v=0`$, then $`Y(a)=0`$ in the coordinate ring.

**Proof.** The defining invariance gives $`(Ya)(k)=Y_1(h\mapsto a(kh))`$ by contracting the first tensor factor of the comultiplication with evaluation at $`k`$. The translated function is the coefficient of $`v`$ against $`f\circ\rho(k)`$, so its derivative at the identity vanishes. Evaluations at the group points separate regular functions. $`\square`$
