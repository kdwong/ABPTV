---
id: harish_chandra.compact_zero_derivative
title: Differentiation on a common zero set in the compact form
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.critical_fiber
- harish_chandra.compact_tangent_sum
- harish_chandra.compact_real_form
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactZeroDerivative
  declarations:
  - Langlands.HarishChandra.Jacquet.CompactRealForm.zero_derivative
---

# Differentiation on a common zero set in the compact form

**Proposition.** Let $`U`$ be the compact real form of $`K`$.
Let $`X`$ belong to the real span of the chosen compact directions,
and let $`b_i`$ be regular functions with $`b_i(1)=0`$ and $`Xb_i=0`$.
If a regular function $`a`$ vanishes on the common zero set of the
$`b_i`$ in $`U`$, then $`(Xa)(1)=0`$.

**Proof.** Suppose otherwise and divide $`a`$ by $`(Xa)(1)`$.
Put $`h=\mathrm{Re}Xa`$ and
$`F=\mathrm{Re}a-(h-1)^2`$. Thus $`F(1)=0`$. Use the
preceding lemma on $`U`$ with the functions $`|b_i|^2`$ and the
curves tangent to $`X`$. The derivative of $`F`$ along these curves
is $`h-2(h-1)\mathrm{Re}(X^2a)`$. At the resulting common
zero we have $`a=0`$ and $`F\ge0`$, so $`h=1`$. The derivative equals
one, contradicting its vanishing. $`\square`$
