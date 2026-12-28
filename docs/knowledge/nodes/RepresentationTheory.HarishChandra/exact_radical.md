---
id: harish_chandra.exact_radical
title: The radical equation on the entire induction at the inducing weight
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_powers
- harish_chandra.opposite_action
- harish_chandra.normalize_relative
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.ExactRadical
  declarations:
  - Langlands.HarishChandra.Jacquet.exact_radical
  - Langlands.HarishChandra.Parabolic.Opposite.radical_in_minimal
  - Langlands.HarishChandra.Parabolic.Splitting.minimal_slope
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.evaluation_weight
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.exact_radical
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The radical equation on the entire induction at the inducing weight

**Lemma.** Let $`A`$ act by $`\chi`$ modulo $`U`$, let $`X`$ have image in $`U`$ and let $`[A,X]=tX`$ for a nonzero $`t`$. If $`f(Av)=\chi f(v)`$ and $`f(Xv)=0`$ for $`v\in U`$, then $`f(Xv)=0`$ for every $`v`$.

**Proof.** For $`v`$ arbitrary, both $`Xv`$ and $`(A-\chi)v`$ belong to $`U`$. Thus $`f(AXv)=\chi f(Xv)=f(XAv)`$. Subtract and divide by $`t`$. $`\square`$

**Corollary.** Let a central Levi grading $`a`$ define opposite parabolics and act by $`\omega`$ on the inducing module. Suppose the minimal nilpotent Lie algebra is spanned by positive radical directions and lifted Levi root directions. Its image contains the radical and the slope of the inducing character vanishes on this image. In normalized induction $`a`$ acts on the quotient by the evaluation kernel by $`\nu_z(a)+\rho_P(a)+\omega`$. A relative ordinary eigenform of this weight annihilates the radical applied to the entire induction.

**Proof.** The positive directions span the radical, and Lie characters vanish on Levi root vectors. Normalized evaluation gives the scalar on the quotient and kills the radical. Apply the lemma to each positive direction and take their span. $`\square`$
