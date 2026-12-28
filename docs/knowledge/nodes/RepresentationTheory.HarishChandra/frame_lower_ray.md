---
id: harish_chandra.frame_lower_ray
title: Comparison of ordinary exponents by regular differentiation
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.frame_estimates
- harish_chandra.transpose_weight
- harish_chandra.relative_lower_ray
- harish_chandra.resolvent_relative
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.FrameLowerRay
  declarations:
  - Langlands.HarishChandra.Jacquet.RegularFrame.lower_ray
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Comparison of ordinary exponents by regular differentiation

Assume the hypotheses of the three estimates for regular averages. Let $`q(v)=r(F_v)(e)`$ be nonzero with $`qA=0`$. Suppose the mean annihilates the images of all compact derivatives. Let $`j:Y\to V^*`$ be injective and contain the averages $`\ell_h`$ in its image. Let $`Y`$ be finitely generated over a finite-dimensional nilpotent Lie algebra $`\mathfrak n`$ whose image is spanned by the $`T_s`$. Suppose

$$
 j((C-\chi)y)=j(y)A,\quad j(T_s y)=-j(y)B_{i(s)},\quad
 B_i A=(A+\alpha_i)B_i,\quad \alpha_i\ge0,\quad\alpha_{i(s)}>0 .
$$

**Theorem.** There exists a nonzero form on $`Y/\mathfrak nY`$ of weight $`\chi-t`$ for $`C`$ for some $`t\ge0`$.

**Proof.** Take $`U=j^{-1}(\mathrm{im}\ell)`$. The mean is bounded by the supremum norm. Thus $`j(U)`$ consists of $`p`$-bounded forms and is stable under precomposition by the specified operators, by the transpose formula. The three estimates and separation now give a relative ordinary exponent on $`U`$. The commutator identity and descent along the lower ray finish the proof. $`\square`$
