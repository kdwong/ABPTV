---
id: harish_chandra.along_cocycle
title: One rational cocycle from regular values on varying dense sets
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.regular_along
- harish_chandra.regular_cocycle
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.AlongCocycle
  declarations:
  - Langlands.HarishChandra.IsRegularAlong.rational_cocycle
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# One rational cocycle from regular values on varying dense sets

**Proposition.** Consider finitely many generically simple families of admissible compact representations. Suppose a nonzero regular specialization along $`w`$ is specified on each increasing interval with the composition law from a common initial module. These values admit a common rational cocycle on a dense set of parameters.

**Proof.** Pick a set generic along $`w`$ for each interval. The intersection of all these sets with the simplicity sets is generic along $`w`$. Restrict each family to that intersection and apply rational transition from the initial module. $`\square`$
