---
id: harish_chandra.opposite_split_square
title: Real splitting and the Killing square of an opposite grading
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.positive_split_square
- harish_chandra.radical_brackets
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.OppositeSplitSquare
  declarations:
  - Langlands.HarishChandra.Parabolic.Opposite.split_span
  - Langlands.HarishChandra.Parabolic.Opposite.positive_square
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Real splitting and the Killing square of an opposite grading

**Lemma.** An element $`b`$ grading an opposite pair has adjoint action diagonalizable with real eigenvalues. If the positive radical is nonzero, its Killing square is positive.

**Proof.** The two parabolics span the whole algebra. In each parabolic subtract the lift of the Levi projection. The remaining radical is spanned by eigenvectors of the indicated sign, and the Levi has eigenvalue zero. A nonzero element of the positive radical is a bracket with the grading element. The preceding lemma applies. $`\square`$
