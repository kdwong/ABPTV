---
id: harish_chandra.persistent_weights
title: Discarding weights occurring on a countable set
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.factor_sections
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.PersistentWeights
  declarations:
  - Langlands.HarishChandra.Jacquet.uncountable_occurrences
  - Langlands.HarishChandra.Jacquet.affine_identity
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Discarding weights occurring on a countable set

**Lemma.** Given countably many properties of a complex parameter and an uncountable set $`D`$, remove from $`D`$ the countably many points covered by properties whose loci in $`D`$ are countable. Every property holding at any remaining point holds at uncountably many parameters in $`D`$. Moreover two scalar affine functions agreeing on an uncountable subset have the same coefficients.

**Proof.** A countable union of countable sets is countable, and deleting such a union leaves an uncountable set. The difference of distinct scalar affine functions has at most one zero. $`\square`$
