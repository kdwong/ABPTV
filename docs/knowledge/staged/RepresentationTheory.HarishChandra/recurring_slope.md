---
id: harish_chandra.recurring_slope
title: The complex Weyl orbit of every recurring slope
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.induced_weights
- harish_chandra.persistent_weights
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.RecurringSlope
  declarations:
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.recurring_slope
---

# The complex Weyl orbit of every recurring slope

**Proposition.** Under the hypotheses of the theorem on ordinary weights on a grading line, suppose that the affine split weight $`c+zb`$ occurs for uncountably many $`z`$. Then $`b`$ is the restriction of a complex Weyl translate of the inducing slope which is zero on the compact Cartan directions.

**Proof.** Apply the affine list theorem to the set of parameters on which the specified weight occurs. There are only finitely many Weyl elements. Hence a single affine entry agrees with the specified weight at uncountably many parameters. Evaluation at two distinct parameters gives equality of the slopes in every split direction. $`\square`$
