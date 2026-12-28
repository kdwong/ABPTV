---
id: harish_chandra.pair_tensor_power
title: Diagonal tensor powers of algebraic pair modules
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.tensor_dual
- harish_chandra.pair_category
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.PairTensorPower
  declarations:
  - Langlands.HarishChandra.PairTensorPower
  - Langlands.HarishChandra.PairTensorPower.linearForms
  - Langlands.HarishChandra.PairTensorPower.linearForms_apply
  - Langlands.HarishChandra.PairTensorPower.ext
  - Langlands.HarishChandra.PairTensorPower.form
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# Diagonal tensor powers of algebraic pair modules

**Definition.** For a finite-dimensional algebraic pair module $`V`$,
a realization of its $`n`$th diagonal tensor power consists of a
finite-dimensional pair module $`W`$ and a multilinear map
$`p:V^n\to W`$ which sends simultaneous compact translates to compact
translates and satisfies

$$
 Xp(v)=\sum_{i=1}^n p(v_1,\ldots,Xv_i,\ldots,v_n).
$$

Restriction by $`p`$ must be a bijection from $`W^*`$ to the space
of scalar $`n`$-linear forms.

**Proposition.** Restriction is a linear isomorphism. Two linear
forms agreeing on pure tensors are equal. Every scalar multilinear
form extends uniquely to a linear form on $`W`$.

**Proof.** Restriction respects addition and scalar multiplication
pointwise. The assertions follow from its bijectivity. $`\square`$
