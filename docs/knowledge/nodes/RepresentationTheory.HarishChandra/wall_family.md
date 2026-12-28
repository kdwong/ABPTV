---
id: harish_chandra.wall_family
title: Realization of a nonzero specialization on a punctured line
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.line_value
- harish_chandra.operator_value
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.WallFamily
  declarations:
  - Langlands.HarishChandra.IsLineSpecialization.wall_family_at
  - Langlands.HarishChandra.IsLineSpecialization.wall_family
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Realization of a nonzero specialization on a punctured line

**Lemma.** Suppose the source of a line of compact realizations is simple off a countable set. Every nonzero regular specialization $`T`$ at $`x`$ is represented by a compact family whose value at $`x`$ equals $`T`$, which intertwines on a co-countable subset of the punctured line and is injective there.

**Proof.** Choose a coefficient nonzero at $`x`$. The numerator of a regular expression for this coefficient is a nonzero polynomial. Exclude its finitely many zeros together with the exceptional sets and $`x`$. Every remaining map is a nonzero map from a simple module and hence injective. Assign $`T`$ at $`x`$. $`\square`$
