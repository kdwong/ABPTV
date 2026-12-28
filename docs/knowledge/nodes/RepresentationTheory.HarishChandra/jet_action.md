---
id: harish_chandra.jet_action
title: An affine family on the space of derivatives
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.jet_order
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Jets.JetAction
  declarations:
  - Langlands.HarishChandra.Jet.IsAffineAction
  - Langlands.HarishChandra.Jet.IsDualPair
  - Langlands.HarishChandra.Jet.contraction
  - Langlands.HarishChandra.Jet.IsAffineAction.initial
  - Langlands.HarishChandra.Jet.IsAffineAction.mixed
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# An affine family on the space of derivatives

Let $`S,T:\mathfrak u\to\mathrm{End}(U)`$ be linear, $`q\in U`$,
and $`B`$ a bilinear form on $`\mathfrak u`$. Use the filtration
$`J`$ by derivatives of $`q`$ with $`S`$.

**Definition.** We consider the following conditions. The operators
$`S`$ and $`S+T`$ are antirepresentations, the $`T_X`$ commute and
$`T_X J_{n+1}\subset J_n`$. On $`J_{n+1}/J_n`$ the commutator
$`[T_X,S_Y]`$ acts by $`B(Y,X)`$. Two finite families $`e_i,z_i`$ are
dual if $`\sum_i B(z_i,X)e_i=X=\sum_i B(X,e_i) z_i`$ for every $`X`$.
For a linear map $`v:\mathfrak u\to U`$ set $`G(v)=\sum_i S_{z_i}v(e_i)`$.

**Lemma.** One has $`T_X q=0`$ and

$$
 T_X S_Y-T_Y S_X=S_Y T_X-S_X T_Y-T_{[X,Y]}.
$$

**Proof.** Apply the order bound at $`n=0`$ and subtract the bracket
identities for $`S+T`$ and $`S`$. $`\square`$
