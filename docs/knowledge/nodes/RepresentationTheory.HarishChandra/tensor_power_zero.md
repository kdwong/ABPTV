---
id: harish_chandra.tensor_power_zero
title: The tensor unit of an algebraic pair
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.pair_tensor_power
- unitary_shimura.harish_chandra_modules
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.TensorPowerZero
  declarations:
  - Langlands.HarishChandra.trivial_pair
  - Langlands.HarishChandra.PairTensorPower.zero
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The tensor unit of an algebraic pair

**Proposition.** The trivial action on a finite-dimensional
complex vector space is an algebraic pair action. The
zero-fold tensor power is realized on the trivial line with
the empty tensor equal to $`1`$.

**Proof.** All compact coefficients are constant regular
functions with zero differential. A form on the line is
uniquely determined by its value at $`1`$, which can be any
complex number. There is precisely one empty tuple. $`\square`$
