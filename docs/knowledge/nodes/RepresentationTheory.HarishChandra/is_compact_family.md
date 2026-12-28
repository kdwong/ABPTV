---
id: harish_chandra.is_compact_family
title: Simultaneous compact realizations and reciprocity
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_family
- harish_chandra.compact_frobenius
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.IsCompactFamily
  declarations:
  - Langlands.HarishChandra.Parabolic.IsCompactFamily
  - Langlands.HarishChandra.Parabolic.IsCompactFamily.equiv
  - Langlands.HarishChandra.Parabolic.Splitting.exists_compact_family
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Simultaneous compact realizations and reciprocity

**Definition.** A compact realization of a family of normalized
inductions is a fixed compact Levi morphism $`q:V\to E`$ such that
$`v\mapsto(k\mapsto q(kv))`$ identifies $`V`$ with the space of regular
equivariant sections, each action makes $`V`$ a pair module, and
$`q`$ intertwines the normalized parabolic actions for every parameter.

**Proposition.** Evaluation at every parameter induces an isomorphism
with algebraic induction. Such a realization exists on the compact
sections for each parabolic splitting of reductive pairs, with
invariant characters trivial on the compact intersection.

**Proof.** Use compact Frobenius reciprocity for the first assertion
and extension of compact sections in a family for the second.
$`\square`$
