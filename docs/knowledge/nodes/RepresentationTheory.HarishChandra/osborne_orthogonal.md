---
id: harish_chandra.osborne_orthogonal
title: Osborne's lemma under diagonalization of the Killing orthogonal
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.good_filtration
- harish_chandra.osborne_diagonal
- harish_chandra.osborne_coordinates
- harish_chandra.osborne_covariant
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Osborne.OsborneOrthogonal
  declarations:
  - Langlands.HarishChandra.Osborne.good_of_diagonal
  - Langlands.HarishChandra.Osborne.finite_of_diagonal
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Osborne's lemma under diagonalization of the Killing orthogonal

**Theorem.** Let $`V`$ be a Harish-Chandra module for a reductive algebraic pair. Let $`i:\mathfrak u\to\mathfrak g`$ be a Lie homomorphism. Suppose $`L=i(\mathfrak u)+\mathfrak k+\mathfrak g^K`$ contains the radical of the Killing form $`B`$. Suppose a single basis diagonalizes $`\mathrm{ad}(X)`$ for every $`X`$ with $`B(X,L)=0`$. Then there is a finite-dimensional generating space $`W`$ and a degree $`N`$ such that $`F_N=R_N`$ as in [[node:harish_chandra.good_filtration|the associated graded condition]]. In particular $`V`$ is finitely generated over $`U(\mathfrak u)`$.

**Proof.** Take the matrix of representatives of the adjoint coordinates relative to this basis. The transformation formula gives the required conjugations, the two change of basis matrices being inverse by the representation law. The diagonal span lemma gives the two remaining assumptions of the covariant matrix theorem. $`\square`$
