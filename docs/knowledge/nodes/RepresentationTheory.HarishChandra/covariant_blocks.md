---
id: harish_chandra.covariant_blocks
title: Direct sums of covariant matrices and central diagonal entries
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.covariant_matrix
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.CovariantBlocks
  declarations:
  - Langlands.HarishChandra.Osborne.IsCovariant.blocks
  - Langlands.HarishChandra.Osborne.covariant_diagonal
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Direct sums of covariant matrices and central diagonal entries

**Lemma.** If $`A`$ and $`B`$ are covariant matrices for the same pair, then the block diagonal matrix $`A\oplus B`$ is covariant. A diagonal matrix of central elements fixed by the compact action is covariant.

**Proof.** Take the direct sums of the respective complex conjugating matrices and of the infinitesimal matrices. For the central diagonal matrix use the identity and zero, respectively. $`\square`$
