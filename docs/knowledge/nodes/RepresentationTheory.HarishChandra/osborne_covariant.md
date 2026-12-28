---
id: harish_chandra.osborne_covariant
title: Nilradical finite generation from a covariant matrix
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.good_filtration
- harish_chandra.osborne_trace
- harish_chandra.osborne_symbols
- harish_chandra.osborne_generators
- harish_chandra.osborne_compact
- harish_chandra.osborne_products
- harish_chandra.osborne_stabilization
- harish_chandra.osborne_matrix
- harish_chandra.commuting_powers
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Osborne.OsborneCovariant
  declarations:
  - Langlands.HarishChandra.Osborne.good_of_matrix
  - Langlands.HarishChandra.Osborne.finite_of_matrix
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Nilradical finite generation from a covariant matrix

**Theorem.** Let $`V`$ be a Harish-Chandra module for the algebraic pair $`(\mathfrak g,K)`$, and let $`i:\mathfrak u\to\mathfrak g`$ be a Lie homomorphism. Put $`L=i(\mathfrak u)+\mathfrak k+\mathfrak g^K`$. Suppose a finite square matrix $`A`$ of elements of $`\mathfrak g`$ transforms by conjugation with complex matrices under $`K`$. Suppose its off-diagonal entries belong to $`L`$ and its diagonal entries span $`\mathfrak g/L`$. Then there is a finite-dimensional generating space $`W`$ and a degree $`N`$ such that $`F_N=R_N`$ as in [[node:harish_chandra.good_filtration|the associated graded condition]]. In particular $`V`$ is finitely generated over $`U(\mathfrak u)`$.

**Proof.** Choose a finite generating space $`W`$ stable under $`\mathfrak k`$ and under compact endomorphisms. Since $`\sigma(X)`$ for $`X\in\mathfrak g^K`$ is a compact endomorphism, the symbols vanish on $`L`$. Hence the matrix of symbols is diagonal and its diagonal spans the image of the symbol map. The traces of positive powers of $`(\sigma(A_{ij}))`$ commute with $`K`$, so they preserve $`W`$. The matrix lemma gives vanishing of the diagonal power sums on $`\iota_0(W)`$. The commuting powers lemma gives a degree $`N`$ in which all products kill this subspace. Thus $`F_N=R_N`$, and the stabilization lemma proves finite generation. $`\square`$
