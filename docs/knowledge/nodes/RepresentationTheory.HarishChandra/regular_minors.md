---
id: harish_chandra.regular_minors
title: Proportionality at a regular specialization
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.regular_specialization
- harish_chandra.simple_parameter
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Specialization.RegularMinors
  declarations:
  - Langlands.HarishChandra.simple_minor
  - Langlands.HarishChandra.IsRegularSpecialization.minor
  - Langlands.HarishChandra.IsRegularSpecialization.proportional
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Proportionality at a regular specialization

**Theorem.** Fix a reductive compact algebraic group. Let $`V_z,W_z`$ have fixed rational compact actions and variable infinitesimal actions, and assume the source compact module is admissible. Let $`S\subseteq\Omega`$ and let $`x`$ lie in the Zariski closure of $`S`$ for the given algebra $`R`$ of functions. Suppose $`V_z,W_z`$ are irreducible for $`z\in S`$. Let $`T,U:V_x\to W_x`$ be [[node:harish_chandra.regular_specialization|regular specializations along $`S`$]]. For any $`v,w\in V`$ and $`f,g\in W^*`$,

$$
 f(Tv)g(Uw)=f(Uv)g(Tw).
$$

In particular, if $`U\ne0`$ then $`T`$ is a scalar multiple of $`U`$.

**Proof.** At each simple parameter the identity holds for any two intertwiners. Indeed, if the second map is nonzero it is an isomorphism, and composing the first map with its inverse gives a scalar endomorphism by [[node:harish_chandra.simple_parameter|Schur's lemma]]. If the second map is zero both sides vanish. The regular values of the two products agree by density. Choose $`w,g`$ with $`g(Uw)\ne0`$. Division by this value and separation by the full dual give $`T=(g(Tw)/g(Uw))U`$. $`\square`$
