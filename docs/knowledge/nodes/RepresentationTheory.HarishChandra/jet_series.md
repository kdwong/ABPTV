---
id: harish_chandra.jet_series
title: A formal solution of the nilradical equations
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jet_primitive
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Jets.JetSeries
  declarations:
  - Langlands.HarishChandra.Jet.coefficient
  - Langlands.HarishChandra.Jet.IsAffineAction.coefficient_mem
  - Langlands.HarishChandra.Jet.IsAffineAction.coefficient_eq
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A formal solution of the nilradical equations

For the affine action $`S,T`$ set $`q_0=q`$ and
$`q_{n+1}=P_{2n+2}(-S q_n)`$, with $`P`$ the simultaneous primitive.

**Theorem.** For all $`n\ge0`$ the functional $`q_n`$ lies in
$`J_{2n+1}`$ and $`T_Xq_{n+1}=-S_Xq_n`$ for all $`X`$.

**Proof.** Put $`q_{-1}=0`$. One has $`T_Xq_0=0`$. Suppose the
assertions hold through $`q_n`$. The mixed bracket equation gives

$$
 T_X S_Y q_n-T_Y S_X q_n
 =-S_Y S_X q_{n-1}+S_X S_Y q_{n-1}+S_{[X,Y]}q_{n-1}=0.
$$

Since $`S_X q_n\in J_{2n+2}`$, the proposition on primitives proves
both assertions for $`q_{n+1}`$. $`\square`$
