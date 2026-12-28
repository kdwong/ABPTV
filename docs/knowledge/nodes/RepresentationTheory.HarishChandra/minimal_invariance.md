---
id: harish_chandra.minimal_invariance
title: A single pairing on each pair of minimal Jacquet modules
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.joint_graded_pairing
- harish_chandra.minimal_pairings
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.MinimalInvariance
  declarations:
  - Langlands.HarishChandra.Jacquet.HasMinimalPairings.of_joint
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A single pairing on each pair of minimal Jacquet modules

**Corollary.** For the minimal pairing hypothesis on $`V`$, it suffices to assume for each submodule $`C`$ finite dimensionality of the two first quotients and a single bilinear form on the oppositely completed Jacquet modules of $`C,C^\vee`$, nondegenerate in the first variable and intertwining both the boundary and the interior grading. One may change the root generators without changing their spans.

**Proof.** The fixed pairing theorem supplies the required pairing for every positive perturbation on each pair of Jacquet modules. Equality of the spans preserves each power of the radicals. $`\square`$
