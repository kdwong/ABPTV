---
id: harish_chandra.centralizer_pair
title: The algebraic pair of a real subset
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.group_fixed_tangent
- harish_chandra.fixing_closure
- harish_chandra.subpair
- harish_chandra.real_centralizer
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CentralizerPair
  declarations:
  - Langlands.HarishChandra.Jacquet.CompactRealForm.centralizer_pair
---

# The algebraic pair of a real subset

**Theorem.** In a Harish-Chandra pair $`(\mathfrak g,K)`$ let
$`S\subset\mathfrak g`$ be a subset. Suppose that
conjugation fixes $`S`$ and the specified spanning compact
directions. Put $`\mathfrak l=\mathfrak z_{\mathfrak g}(S)`$.
Let $`H`$ be the algebraic closure of the subgroup of the compact
real form fixing $`S`$ pointwise. Then
$`(\mathfrak l,H)`$ is a closed subpair with full compact Lie
intersection. Its compact group fixes $`S`$ pointwise.

**Proof.** The algebraic closure of the stabilizer is reductive and fixes $`S`$. Hence it
preserves $`\mathfrak l`$. Differentiation of its action on $`S`$
places its Lie algebra in $`\mathfrak k\cap\mathfrak l`$.
Conversely every element of the intersection is a sum of a
real and an imaginary part in that intersection. Both real
directions centralize $`S`$ and so are
tangent to the closure by the compact stabilizer theorem. The
closed subpair theorem applies. $`\square`$
