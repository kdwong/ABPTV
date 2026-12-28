---
id: harish_chandra.scalar_trace_family
title: Scalar traces on an entire generically simple family
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.polynomial_scalar
- harish_chandra.polynomial_trace
- harish_chandra.covariant_matrix
- harish_chandra.osborne_compact
- harish_chandra.infinitesimal_trace
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Osborne.ScalarTraceFamily
  declarations:
  - Langlands.HarishChandra.Osborne.IsCovariant.scalar_family
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Scalar traces on an entire generically simple family

**Theorem.** Let $`\sigma_z`$, $`z\in\mathbf C`$, be a family of compatible actions on a fixed admissible compact module. Assume that all coefficients of words in the compact and Lie actions are polynomial in $`z`$, and that the pair modules are irreducible outside a countable set. For every covariant matrix $`A`$ and every $`d\geq0`$, the trace of $`\sigma_z(A)^d`$ is scalar at every parameter.

**Proof.** The covariance formulas give commutation with both actions. The traces have polynomial matrix coefficients by the polynomial trace lemma. Apply the proposition on polynomial families of endomorphisms. $`\square`$
