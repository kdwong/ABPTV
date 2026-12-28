---
id: harish_chandra.jet_primitive
title: Solving the simultaneous multiplication equations
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jet_euler
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Jets.JetPrimitive
  declarations:
  - Langlands.HarishChandra.Jet.primitive
  - Langlands.HarishChandra.Jet.IsAffineAction.primitive_spec
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Solving the simultaneous multiplication equations

Let $`G`$ be the contraction defined by the dual families. For
$`v:\mathfrak u\to U`$ linear write $`(T u)(X)=T_Xu`$.

**Proposition.** If $`v`$ takes values in $`J_m`$ and satisfies
$`T_Xv(Y)=T_Yv(X)`$, there is a solution $`u\in J_{m+1}`$ of
$`T_Xu=v(X)`$ for every $`X`$.

**Proof.** Set $`P_0(v)=0`$. For $`m\ge0`$ put

$$
 P_{m+1}(v)=\frac{1}{m+1}
 \left(G(v)+P_m((m+1)v-TG(v))\right).
$$

For $`v`$ of values in $`J_{m+1}`$ satisfying the compatibility
equations, the corrected system takes values in $`J_m`$ by the Euler
identity, and satisfies the compatibility equations by commutation
of the $`T_X`$. Induction now gives $`T_X P_{m+1}(v)=v(X)`$.
The order bound follows since $`G(v)`$ belongs to $`J_{m+2}`$. $`\square`$
