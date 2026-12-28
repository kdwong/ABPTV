---
id: harish_chandra.ordinary_generation
title: Generation of the standard module from opposite exponents
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.ray_head
- harish_chandra.evaluation_ray
- harish_chandra.parabolic_pairing
- harish_chandra.ordinary_vanishing
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.OrdinaryGeneration
  declarations:
  - Langlands.HarishChandra.Parabolic.ordinary_generation
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Generation of the standard module from opposite exponents

**Theorem.** Let $`V`$ be a normalized parabolic induction from an irreducible admissible Levi module. Suppose the ordinary bound for evaluation in its finite dual, opposite comparison for all submodules of $`V`$ at all exponents, the Harish-Chandra property of the opposite ordinary restriction of $`V`$, and a graded pairing from the completed dual to the opposite completion of $`V`$. Then $`V`$ has a greatest proper submodule and is finitely generated over the enveloping algebra.

**Proof.** Duality of induction supplies the separating evaluation in $`V^\vee`$. Its quotient is nonzero and simple. The grading acts there by the prescribed scalar, and the nilradical kills it. The opposite ordinary restriction has algebraic grading because its central endomorphisms form a finite-dimensional space. The pairing thus gives an ordinary exponent on the opposite lower ray. Apply the criterion for a simple quotient detected by this ray. $`\square`$
