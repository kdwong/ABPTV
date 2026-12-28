---
id: harish_chandra.induced_relative
title: Reduction of strict relative exponents to the ordinary lines on the whole induction
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.induced_weights
- harish_chandra.strict_ordinary
- harish_chandra.split_evaluation
- harish_chandra.killing_coordinates
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.InducedRelative
  declarations:
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.induced_relative
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Reduction of strict relative exponents to the ordinary lines on the whole induction

**Theorem.** Suppose the hypotheses of the ordinary weights theorem for a grading line hold, with the real split directions spanning the ambient algebra modulo the compact and minimal nilpotent algebras. Suppose a split direction $`x`$ represents the grading element $`a`$, and use simultaneous root generators with nonnegative weights at $`x`$. Write $`\chi`$ for the evaluation weight at zero. Suppose every ordinary affine weight of the whole family occurring uncountably often with slope supplied by the complex Weyl list has either constant term of strictly larger real part at $`x`$, or constant term $`\chi`$ at $`x`$ and the evaluation slope on all split directions. Then at an uncountable set of parameters every relative ordinary exponent at $`x`$ is drawn from a countable list of affine functions with constant terms of strictly larger real part than $`\chi`$.

**Proof.** The ordinary weights theorem supplies the list and verifies the condition on each occurring member. Apply the strict ordinary bound to the evaluation kernel. The kernel is stable by the evaluation law. The only relative weights to exclude have constant term $`\chi`$ at $`x`$ and the evaluation slope. Their loci are countable by the split evaluation theorem, using the orbit identities for the grading line. $`\square`$
