---
id: harish_chandra.evaluation_ray
title: The opposite ordinary ray supplied by evaluation
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.graded_pairing
- harish_chandra.jacquet_estimate
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.EvaluationRay
  declarations:
  - Langlands.HarishChandra.Jacquet.ExcludesRay.polynomial
  - Langlands.HarishChandra.Jacquet.GradedPairing.of_evaluation
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The opposite ordinary ray supplied by evaluation

**Proposition.** Let $`q`$ be a nonzero evaluation of exponent $`\chi`$, annihilating the first power of the nilradical. Suppose that the ordinary exponent bound on its kernel holds and that the opposite ordinary quotient has algebraic grading. Under a graded pairing in the direction from the given evaluation to the opposite completion, the opposite ordinary quotient has some eigenform on $`\chi-\mathbb R_{\ge0}`$.

**Proof.** If $`p`$ annihilates the kernel modulo the first power of the nilradical, then $`p(X)(X-\chi)`$ annihilates the entire ordinary quotient. Composing $`q`$ with a functional nonzero on the image gives an eigenform. The comparison for graded pairings gives an eigenform on the stated ray. $`\square`$
