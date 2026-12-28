---
id: harish_chandra.dual_evaluation
title: Evaluation on induction from the contragredient Levi module
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.pair_induction
- harish_chandra.normalized_induction
- harish_chandra.long_operator
- harish_chandra.tensor_dual
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.DualEvaluation
  declarations:
  - Langlands.HarishChandra.PairInduction.injective_lift_iff
  - Langlands.HarishChandra.Parabolic.dualCharacter
  - Langlands.HarishChandra.Parabolic.dualEvaluation
  - Langlands.HarishChandra.Parabolic.dualEvaluation_separates
  - Langlands.HarishChandra.Parabolic.dualEvaluation_group
  - Langlands.HarishChandra.Parabolic.dualEvaluation_lie
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Evaluation on induction from the contragredient Levi module

**Definition.** Let $`P,\bar P`$ be opposite parabolics with Levi $`L`$ and
$`H=K\cap L`$. Let $`E`$ be an algebraic $`(\mathfrak l,H)`$-module with
actions $`(\tau,d)`$ and let $`E^\vee`$ be its finite contragredient. The
dual character of $`\nu`$ is $`Z\mapsto-\nu(Z)`$. Let $`\delta\colon X^\vee\to E^\vee`$ be a parabolic
morphism for the dual inducing data. Denote its Frobenius lift by
$`\Delta\colon X^\vee\to I_P(E^\vee,-\nu)`$. Define

$$
 e(f)=(\Delta f)(1)=\delta f\in E^\vee\subset E^*.
$$

**Proposition.** The lift $`\Delta`$ is injective if and only if the translates of $`\delta`$ separate $`X^\vee`$. In that case the translates of $`e`$ separate $`X^\vee`$. Under the usual
identification of the Levi factors and $`\rho_P|_{\mathfrak l} =-\rho_{\bar P}|_{\mathfrak l}`$, one has

$$
 e(\pi^\vee(k^{-1})f)(x)=(ef)(\tau(k)x),\qquad
 e(-d\pi^\vee(Z)f)(x)=(ef)((d(Z)+(\nu+\rho_{\bar P})(Z))x)
$$

for every $`k\in H`$, $`Z\in\mathfrak l`$, $`x\in E`$ and $`f\in X^\vee`$.

**Proof.** By [[node:harish_chandra.pair_induction|Frobenius reciprocity]]
the translates of evaluation separate an induced module. Apply this
to $`\Delta f`$ and use $`(\Delta f)(w)=\delta(w f)`$ for every product $`w`$ of generators. The inclusion of the finite dual into the full dual is injective. Evaluation intertwines the parabolic
actions. The compact action on the contragredient uses inversion, and
the Lie algebra action on $`E^\vee`$ is minus the transpose. The scalar
in the dual inducing action is $`-\nu+\rho_P=-(\nu+\rho_{\bar P})`$,
which gives the second formula. $`\square`$
