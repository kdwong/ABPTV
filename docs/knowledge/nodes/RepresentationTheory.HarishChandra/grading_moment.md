---
id: harish_chandra.grading_moment
title: Polynomial moments of a grading element
kind: definition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.polynomial_translation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.GradingMoment
  declarations:
  - Langlands.HarishChandra.Osborne.moment
  - Langlands.HarishChandra.Osborne.moment_one
  - Langlands.HarishChandra.Osborne.translate_moment
  - Langlands.HarishChandra.Osborne.aeval_intertwine
  - Langlands.HarishChandra.Osborne.moment_positive
  - Langlands.HarishChandra.Osborne.moment_negative
verification:
  definition: accepted
  proof: accepted
  alignment: aligned
---

# Polynomial moments of a grading element

For $`A\in\mathrm{End}(V)`$ define the bilinear map
$`m:V^*\times V\to\mathbb C[X]^*`$ by $`m(f,v)(p)=f(p(A)v)`$.
Then $`m(f,v)(1)=f(v)`$ and $`T^n m(f,v)(p)=f(p(A+n)v)`$.

**Lemma.** If $`[A,B]=nB`$ and $`[A,C]=-nC`$ for
$`n\in\mathbb N`$, then

$$
 m(f,Bv)=T^n m(fB,v),\qquad
 m(fC,v)=T^n m(f,Cv).
$$

**Proof.** Substitution $`X\mapsto X+1`$ iterated $`n`$ times
gives $`X+n`$. For $`A_1U=UA_2`$ one has
$`p(A_1)U=Up(A_2)`$, first for constants and powers and
then for all polynomials by linearity. Apply this to
$`AB=B(A+n)`$ and $`(A+n)C=CA`$. $`\square`$
