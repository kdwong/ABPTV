---
id: harish_chandra.compact_bilinear
title: Bilinear maps into the space of compact sections
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.compact_induction
- harish_chandra.compact_differential
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactBilinear
  declarations:
  - Langlands.HarishChandra.rational_tensor
  - Langlands.HarishChandra.CompactInduction.lift_bilinear
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Bilinear maps into the space of compact sections

**Lemma.** The tensor product of two rational $`K`$-modules is rational
for the diagonal action.

**Proof.** For a pure tensor, choose finite-dimensional invariant spaces
containing its two factors. Their tensor product has finite-dimensional
image containing the orbit of the tensor. Regularity of each coefficient
follows from the product rule for bilinear coefficients. Addition gives
the assertion for arbitrary tensors. $`\square`$

**Proposition.** For rational $`K`$-modules $`U,V`$, any $`H`$-equivariant
bilinear map $`B\colon U\times V\to E`$ lifts to a $`K`$-equivariant
bilinear map $`L\colon U\times V\to C`$, where $`C`$ is the space of
[[node:harish_chandra.compact_induction|compact sections]]. Its
evaluation at the identity is $`B`$.

**Proof.** Apply compact Frobenius reciprocity to $`U\otimes V`$ and the
linear map from the tensor product corresponding to $`B`$. Restrict the
result to pure tensors. $`\square`$
