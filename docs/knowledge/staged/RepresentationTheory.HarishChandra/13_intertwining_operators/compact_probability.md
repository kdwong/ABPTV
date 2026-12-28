---
id: unitary_shimura.compact_probability
title: Normalized Haar measure on the full compact group
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- harish_chandra.compact_real_form
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactProbability
  declarations:
  - Langlands.RealCoveringGroups.compact_probability
---

# Normalized Haar measure on the full compact group

**Lemma.** A compact Hausdorff topological group carries a Borel probability measure invariant under all left and right translations and positive on every nonempty open set.

**Proof.** Normalize a left Haar measure to have mass one on the entire group. Every right translate is again a left Haar probability. Uniqueness gives right invariance. Positivity on nonempty open sets is the positivity property of Haar measure. $`\square`$
