---
id: harish_chandra.central_parabolic_part
title: The central component on a parabolic
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.lift_radical_brackets
- harish_chandra.central_part
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.CentralParabolicPart
  declarations:
  - Langlands.HarishChandra.Parabolic.ParabolicProjection.central_part
---

# The central component on a parabolic

**Lemma.** Retain the hypotheses of the preceding lemma, with compatible Levi and ambient projections and sections. Then $`\epsilon_G i_B=e_1\epsilon_M q_B`$, where $`i_B`$ is the inclusion and $`q_B`$ the Levi projection of the enlarged parabolic.

**Proof.** Subtract the lift of the Levi component. The difference belongs to the enlarged radical, hence is a bracket by the preceding lemma. Its ambient central projection is zero. On the lift, the equality follows immediately from compatibility of the projections and sections with the Levi inclusions. $`\square`$
