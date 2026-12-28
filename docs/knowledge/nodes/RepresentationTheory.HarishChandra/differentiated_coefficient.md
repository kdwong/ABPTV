---
id: harish_chandra.differentiated_coefficient
title: Infinitesimal translates of regular coefficients
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.invariant_coefficient
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.MatrixCoefficients.DifferentiatedCoefficient
  declarations:
  - Langlands.HarishChandra.Orbit.differentiated_coefficient
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Infinitesimal translates of regular coefficients

**Lemma.** Let $`\rho`$ have differential $`T`$ in the direction $`Y`$ on an affine group $`K`$. If $`a(k)=f(\rho(k)v)`$ is a regular coefficient, then $`(Ya)(k)=f(\rho(k)Tv)`$ for every $`k\in K`$.

**Proof.** Evaluate the left-invariant derivation on the coefficient at $`k`$ by evaluating the tangent vector at $`1`$ on $`h\mapsto a(kh)`$. This is the coefficient of $`v`$ against $`f\circ\rho(k)`$. The defining property of the differential gives the assertion. $`\square`$
