---
id: harish_chandra.permuted_diagonal
title: Covariant diagonal matrices on permuted central families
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
  - LanglandsLean.RepresentationTheory.HarishChandra.InfinitesimalCharacters.PermutedDiagonal
  declarations:
  - Langlands.HarishChandra.Osborne.covariant_permuted
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Covariant diagonal matrices on permuted central families

**Lemma.** Let $`(Z_i)_{i\in J}`$ be a finite family of central Lie elements permuted by the compact group. Then the diagonal matrix with entries $`Z_i`$ is covariant.

**Proof.** For each $`k`$ choose a permutation $`e`$ with $`kZ_i=Z_{e(i)}`$. Use the matrix $`U_{ij}=\delta_{j,e(i)}`$ and its inverse. The infinitesimal identity holds with the zero matrix since all $`Z_i`$ are central. $`\square`$
