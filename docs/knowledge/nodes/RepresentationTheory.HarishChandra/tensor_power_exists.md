---
id: harish_chandra.tensor_power_exists
title: Existence of all finite tensor powers
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.tensor_power_zero
- harish_chandra.tensor_power_succ
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.TensorPowerExists
  declarations:
  - Langlands.HarishChandra.pair_tensor_power
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Existence of all finite tensor powers

**Theorem.** Every finite-dimensional algebraic pair module $`V`$
admits a diagonal tensor power of every degree $`n\ge0`$ with the
universal property for scalar multilinear forms.

**Proof.** The empty tensor gives degree zero by
[[node:harish_chandra.tensor_power_zero]]. Adjoin one factor
at a time using [[node:harish_chandra.tensor_power_succ]].
Induction gives the assertion for every $`n`$. $`\square`$
