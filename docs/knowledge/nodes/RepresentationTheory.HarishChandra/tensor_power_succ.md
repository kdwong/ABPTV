---
id: harish_chandra.tensor_power_succ
title: Adjoining one factor to a diagonal tensor power
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.pair_tensor_power
- harish_chandra.tensor_dual
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.TensorPowerSucc
  declarations:
  - Langlands.HarishChandra.PairTensorPower.cons
  - Langlands.HarishChandra.PairTensorPower.cons_apply
  - Langlands.HarishChandra.PairTensorPower.cons_universal
  - Langlands.HarishChandra.PairTensorPower.cons_differential
  - Langlands.HarishChandra.PairTensorPower.succ
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Adjoining one factor to a diagonal tensor power

**Proposition.** Let $`p:V^n\to W`$ realize the diagonal tensor
power of the finite-dimensional pair module $`V`$. Then
$`(v_0,\ldots,v_n)\mapsto v_0\otimes p(v_1,\ldots,v_n)`$
realizes the next diagonal tensor power on $`V\otimes W`$.

**Proof.** Restricting a scalar form on $`V\otimes W`$ gives
a bilinear form on $`V\times W`$. Such forms correspond bijectively
to linear maps $`V\to W^*`$, hence to linear families of $`n`$-linear
forms on $`V`$, which in turn are exactly the $`(n+1)`$-linear forms.
The diagonal compact action is immediate. The differentiated
tensor product action has one term acting on $`v_0`$ and the sum
over the remaining positions by the hypothesis on $`p`$.
The two actions are compatible by [[node:harish_chandra.tensor_dual]].
$`\square`$
