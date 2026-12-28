---
id: harish_chandra.split_extension
title: Extension of a compact representation across the split summand
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.split_levi
- harish_chandra.compact_differential
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.SplitLevi
  declarations:
  - Langlands.HarishChandra.IsSplitLevi.trivial_extension
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Extension of a compact representation across the split summand

**Theorem.** Let $`(\mathfrak m_0,C)`$ have split summand described by $`Y_y`$. Every irreducible finite-dimensional rational representation $`\tau`$ of $`C`$ extends to an irreducible admissible $`(\mathfrak m_0,C)`$-module on which all $`Y_y`$ act by zero.

**Proof.** Compose the projection with the differential of $`\tau`$. The conjugation identity for tangent vectors gives covariance. Differentiating covariance gives the bracket identity with a compact first argument. The split summand is central and acts by zero, which proves the remaining bracket identities. Irreducibility follows by restriction to $`C`$. Each multiplicity space is contained in a space of linear maps between finite-dimensional spaces. $`\square`$
