---
id: harish_chandra.system_rescaling
title: Change of scalar normalization of a rational system
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.standard_system
- harish_chandra.normalize_along
- harish_chandra.rational_cocycle
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Normalization.SystemRescaling
  declarations:
  - Langlands.HarishChandra.IsStandardSystem.rescale
---

# Change of scalar normalization of a rational system

**Lemma.** Suppose that $`D_{ij}`$ form a standard system and $`c_i`$ are nonzero complex numbers. Every system whose values on increasing intervals are $`(c_j/c_i)D_{ij}`$ is a standard system.

**Proof.** The nonzero regular line at each interval is unchanged. In a product the two occurrences of the intermediate constant cancel. If $`A_{ij}(z)`$ is a simultaneous rational cocycle giving the original values, then $`(c_j/c_i)A_{ij}(z)`$ is such a cocycle for the new values. Multiplication by a constant can be absorbed into the functional defining a matrix coefficient. $`\square`$
