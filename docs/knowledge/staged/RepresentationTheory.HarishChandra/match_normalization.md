---
id: harish_chandra.match_normalization
title: Coherent normalizations on a common compact space
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.system_scalars
- harish_chandra.system_rescaling
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Normalization.MatchNormalization
  declarations:
  - Langlands.HarishChandra.IsStandardSystem.match_normalization
---

# Coherent normalizations on a common compact space

**Lemma.** Let $`D`$ and $`D'`$ be two standard rational systems
on the same compact vector space and the same ordered chambers with
an initial chamber. The Lie algebra actions may differ. Suppose
the maps agree on every increasing interval. For any new standard
rational normalization $`B'`$ of the second family, the first family
admits a normalization $`B`$ agreeing with $`B'`$ on increasing
intervals.

**Proof.** The scalar comparison theorem gives nonzero numbers
$`c_i`$ with $`B'_{ij}=(c_j/c_i)D'_{ij}`$ on the increasing intervals.
Apply the same ratios to the first system. Its values remain a
standard rational system by the rescaling theorem and the resulting
linear maps agree. $`\square`$
