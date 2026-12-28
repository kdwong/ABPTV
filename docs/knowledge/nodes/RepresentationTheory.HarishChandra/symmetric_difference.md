---
id: harish_chandra.symmetric_difference
title: Symmetry of the compact Casimir difference
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.casimir_difference
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.KTypes.SymmetricDifference
  declarations:
  - Langlands.HarishChandra.Casimir.difference_symmetric
  - Langlands.HarishChandra.Casimir.difference_orthogonal
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Symmetry of the compact Casimir difference

**Lemma.** Suppose each $`D_i`$ is skew symmetric, $`A_{ijk}=-A_{ikj}`$, and $`R_{jk}=R_{kj}`$. On a finite list of vectors use the sum of the scalar products on the components. The operator $`B`$ of [[node:harish_chandra.casimir_difference|the difference formula]] is symmetric for this scalar product. Two eigenvectors for distinct real eigenvalues are orthogonal.

**Proof.** In the term with coefficients $`A_{ijk}`$ interchange $`j`$ and $`k`$ and move $`D_i`$ across the scalar product. The two signs cancel. In the term with $`R_{jk}`$ interchange $`j`$ and $`k`$. For two eigenvectors the difference of the eigenvalues times their scalar product is therefore zero. $`\square`$
