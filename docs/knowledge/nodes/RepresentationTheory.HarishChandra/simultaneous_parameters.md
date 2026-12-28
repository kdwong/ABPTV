---
id: harish_chandra.simultaneous_parameters
title: A common domain of invertibility for finitely many families
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.ordinary_parameters
- harish_chandra.line_value
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.SimultaneousParameters
  declarations:
  - Langlands.HarishChandra.IsLineSpecialization.simultaneous
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A common domain of invertibility for finitely many families

For a finite collection of generically simple families, fix
nonzero line specializations for certain ordered pairs. There
exist representatives of the specified specializations on a
common complement of a countable set on which every module is
simple and every prescribed map is invertible.

**Proof.** Take the union of all exceptional sets, including
the reducibility points. For each prescribed pair take one
coefficient nonzero at the specialization point. Exclude its
finitely many zeros on the common domain. The resulting maps
are nonzero between simple modules, hence bijective. $`\square`$
