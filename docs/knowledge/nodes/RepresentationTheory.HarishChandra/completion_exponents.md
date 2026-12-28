---
id: harish_chandra.completion_exponents
title: Lower rays of ordinary and completed exponents
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.lowest_lift
- harish_chandra.eigenform_polynomial
- harish_chandra.jacquet_bounds
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.CompletionExponents
  declarations:
  - Langlands.HarishChandra.Jacquet.eigenform_of_weight
  - Langlands.HarishChandra.Jacquet.ray_iff_completion
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Lower rays of ordinary and completed exponents

**Theorem.** Suppose the grading acts algebraically on the ordinary quotient, and the generating weights of $`\mathfrak n`$ form a finite set of positive real numbers. Each lower ray meets the ordinary eigenform spectrum if and only if it meets the eigenvector spectrum of the completion.

**Proof.** The forward direction is the lifting of a lowest eigenvector. Conversely, the absence of ordinary eigenforms on the ray gives an annihilator nonzero on this ray. Propagation to higher coinvariants with the zero evaluation gives such an annihilator in every degree. Every component of a weight vector on the ray is therefore zero. $`\square`$
