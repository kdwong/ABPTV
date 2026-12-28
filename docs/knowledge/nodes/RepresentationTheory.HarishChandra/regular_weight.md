---
id: harish_chandra.regular_weight
title: Leibniz formulas and change of weight
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.regular_operator
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.RegularOperator
  declarations:
  - Langlands.HarishChandra.Jacquet.regularField_apply
  - Langlands.HarishChandra.Jacquet.regularOperator_leibniz
  - Langlands.HarishChandra.Jacquet.regular_weight
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Leibniz formulas and change of weight

**Lemma.** One has $`D_c f=\sum_j c_jD_j f`$ and $`T=T_{b,D}`$ satisfies $`T(fg)=(Tf-fT1)g+fTg`$. If $`Dd=td`$, then for every integer $`n\ge0`$,

$$
 d^n T_{b,D}f=T_{b-nt,D}(d^nf).
$$

**Proof.** The first identity is linearity of evaluation. Apply the Leibniz rule, using $`D1=0`$ and $`D(d^n)=ntd^n`$ by induction. $`\square`$
