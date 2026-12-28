---
id: unitary_shimura.stage_exponent
title: Strict exponents after induction in stages
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.weyl_exponent
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.StageExponent
  declarations:
  - Langlands.RealCoveringGroups.IsParabolicallyPositive.stage_minimal
  - Langlands.RealCoveringGroups.IsParabolicallyPositive.stage_weight
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Strict exponents after induction in stages

**Proposition.** Let $`\Phi`$ be a finite reduced crystallographic root system with positive system $`\Phi^+`$ and simple roots $`\Delta`$. Let $`\Phi_M`$ correspond to $`J\subseteq\Delta`$, let $`\Phi_L\supseteq\Phi_M`$ be a Levi subsystem and put $`R=\Phi_L\cap\Phi^+`$. Let $`\xi`$ vanish on the simple coroots in $`J`$ and be strictly positive on the other simple coroots. Let $`x`$ be nonnegative on $`\Phi^+`$ and strictly positive on $`\Delta\setminus J`$. Suppose $`v`$ carries $`\Phi_M^+`$ into $`R`$, $`w`$ carries $`R`$ into $`\Phi^+`$ and, if $`v\ne1`$, some root of $`R`$ is made negative by $`v^{-1}`$. Then $`wv`$ is minimal modulo $`W_M`$ on the right.

Let $`c_j,d_r,e`$ be nonnegative real numbers, indexed by $`j\in J`$ and $`r\in R`$ for the first two families. Suppose that for $`v=1`$ some $`r\in R`$ satisfies $`d_r>0`$ and $`x(r)>0`$. Then

$$
 x(wv\xi)-x(\xi)-\sum_{j\in J}c_j x(wv\alpha_j)
   -\sum_{r\in R}d_r x(wr)-e<0 .
$$

**Proof.** The two positivity conditions imply $`wv\Phi_M^+\subseteq\Phi^+`$. The second sum is nonnegative. For $`wv\ne1`$ apply [[node:unitary_shimura.weyl_exponent|strict Weyl dominance]]. For $`wv=1`$ we have $`w=v^{-1}`$. The positivity of $`w`$ on $`R`$ forces $`v=1`$. Hence $`w=1`$ and the second sum is strictly positive. $`\square`$
