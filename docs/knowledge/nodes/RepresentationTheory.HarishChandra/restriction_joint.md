---
id: harish_chandra.restriction_joint
title: Restriction on the simultaneous action
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.levi_coinvariants
- harish_chandra.normalized_induction
- harish_chandra.pair_category
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Modules.RestrictionJoint
  declarations:
  - Langlands.HarishChandra.PairEmbedding.restrict_joint
  - Langlands.HarishChandra.PairEmbedding.restrict_relations
  - Langlands.HarishChandra.PairEmbedding.inverse_words
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Restriction on the simultaneous action

**Lemma.** For an embedding $`c`$ of Harish-Chandra pairs, denote by
$`c_*`$ the map on words applying the group and Lie maps to their
respective generators. The simultaneous action of the restricted
pair module is composition of the original simultaneous action
with $`c_*`$. It satisfies the relations of the smaller pair.
Embeddings inverse on the two sorts of generators induce inverse
maps on words.

**Proof.** The two descriptions agree on every generator and
therefore on products. The assertion about the relations follows
from [[node:harish_chandra.levi_coinvariants|restriction to a pair]].
$`\square`$
