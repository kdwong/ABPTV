---
id: harish_chandra.group_embedding_properties
title: Injectivity and agreement of the differentials
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.group_embedding
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.GroupEmbedding
  declarations:
  - Langlands.HarishChandra.GroupEmbedding.injective
  - Langlands.HarishChandra.GroupEmbedding.differential_injective
  - Langlands.HarishChandra.PairEmbedding.toGroup_di
---

# Injectivity and agreement of the differentials

**Lemma.** A closed embedding is injective on points and on Lie
algebras. For an embedding of pairs the differential of the group
map equals the given map on compact Lie algebras.

**Proof.** Lift each regular function on the smaller group to a
regular function on the larger group. Equality on all such
functions determines a point and equality on their derivatives
determines an identity derivation. The final assertion follows
from uniqueness of the differential. $`\square`$
