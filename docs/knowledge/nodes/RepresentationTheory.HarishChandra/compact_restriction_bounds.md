---
id: harish_chandra.compact_restriction_bounds
title: Bounds on restriction to a compact form
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_real_restriction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactRealRestriction
  declarations:
  - Langlands.HarishChandra.Jacquet.compactSup_le
  - Langlands.HarishChandra.Jacquet.compactSup_point
  - Langlands.HarishChandra.Jacquet.compactSup_one
  - Langlands.HarishChandra.Jacquet.compactSup_mul
  - Langlands.HarishChandra.Jacquet.compactMean_le
  - Langlands.HarishChandra.Jacquet.compact_separates
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Bounds on restriction to a compact form

**Lemma.** The compact seminorm is bounded by any nonnegative common bound on pointwise moduli. It dominates pointwise moduli, is submultiplicative and satisfies $`p(1)\le1`$. If $`\mu`$ has mass one, $`|m(f)|\le p(f)`$. For injective $`\iota`$, the restricted algebra separates points.

**Proof.** Apply the supremum norm inequalities and the triangle inequality for integrals. The evaluation homomorphisms at two distinct points of the algebraic group are distinct. $`\square`$
