---
id: harish_chandra.parabolic_stage
title: Parabolic induction in stages from the inverse image condition
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.preimage_radicals
- harish_chandra.is_compact_family
- harish_chandra.family_stages
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.ParabolicStage
  declarations:
  - Langlands.HarishChandra.Parabolic.IsParabolicStage
  - Langlands.HarishChandra.Parabolic.IsParabolicStage.compact
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Parabolic induction in stages from the inverse image condition

**Definition.** For nested Levi pairs a parabolic $U$ is obtained from an outer parabolic $A$ and an inner parabolic $B$ if its compact embedding is the composite, $\operatorname{Lie}(U)$ is the inverse image of $\operatorname{Lie}(B)$ under the outer projection, and the projections to the final Levi compose. Require also that the direct character, pulled back to $\operatorname{Lie}(B)$, be the sum of the outer and inner characters on this algebra.

**Proposition.** If the outer character is invariant and trivial on the compact Levi algebra, then any direct compact family is the outer induction of the inner compact family. The outer evaluation is independent of the parameter and its composite with the inner evaluation is the direct evaluation.

**Proof.** The outer compact family exists on regular sections. The preceding lemma yields the splitting of the two radicals in the direct one. Apply normalized induction in stages, with the equality of the characters in the definition, and transport the outer evaluation to the direct realization. $\square$
