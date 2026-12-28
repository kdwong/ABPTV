---
id: harish_chandra.polynomial_trace
title: Polynomial dependence of traces of matrix powers
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.affine_induction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.PolynomialTrace
  declarations:
  - Langlands.HarishChandra.Osborne.polynomial_trace
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Polynomial dependence of traces of matrix powers

**Lemma.** Let $`\sigma_z`$ be a family of Lie actions with fixed compact action. Suppose that all matrix coefficients of the operators attached to words in the two actions lie in a given algebra of scalar functions. Then the matrix coefficients of $`\mathrm{tr}(\sigma_z(A)^d)`$ belong to the same algebra for each square matrix $`A`$ of Lie elements and each $`d\geq 0`$.

**Proof.** Each entry of the power is a sum of operators attached to words of length $`d`$. This follows by induction from the rule of matrix multiplication. Take the sum of the diagonal entries. $`\square`$
