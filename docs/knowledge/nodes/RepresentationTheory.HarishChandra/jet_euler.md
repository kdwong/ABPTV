---
id: harish_chandra.jet_euler
title: The Euler operator on the associated graded space
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jet_action
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Jets.JetEuler
  declarations:
  - Langlands.HarishChandra.Jet.euler
  - Langlands.HarishChandra.Jet.euler_apply
  - Langlands.HarishChandra.Jet.IsAffineAction.euler_order
  - Langlands.HarishChandra.Jet.IsAffineAction.correction
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The Euler operator on the associated graded space

In the notation of the affine action let $`C=\sum_i S_{z_i}T_{e_i}`$.

**Lemma.** On $`J_{m+1}/J_m`$, the operator $`C`$ acts by $`m`$.
If $`v`$ takes values in $`J_{m+1}`$ and $`T_Xv(Y)=T_Yv(X)`$, then

$$
 (m+1)v(X)-T_XG(v)\in J_m.
$$

**Proof.** The initial functional is killed by $`C`$. If $`u\in J_{m+1}`$,
commuting $`T_{e_i}`$ past $`S_Y`$ and interchanging the two derivatives
modulo lower order gives
$`C S_Yu\equiv S_Y Cu+\sum_i B(Y,e_i)S_{z_i}u=S_Y Cu+S_Y u`$
modulo $`J_{m+1}`$. This proves the first assertion by induction.
For the second assertion commute $`T_X`$ past $`S_{z_i}`$ and use
the symmetry condition. Modulo $`J_m`$ this gives
$`T_XG(v)\equiv C v(X)+\sum_i B(z_i,X)v(e_i)=(m+1)v(X)`$.
$`\square`$
