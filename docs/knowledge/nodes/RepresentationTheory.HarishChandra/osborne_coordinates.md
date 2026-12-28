---
id: harish_chandra.osborne_coordinates
title: A matrix dual to the adjoint action
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.osborne_killing
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Osborne.OsborneCoordinates
  declarations:
  - Langlands.HarishChandra.Osborne.adjoint_coordinates
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A matrix dual to the adjoint action

**Lemma.** Fix a basis of a finite-dimensional reductive complex Lie algebra in an algebraic Harish-Chandra pair. There is a matrix $A$ of elements of $\mathfrak g$ with $B(X,A_{ij})=(\operatorname{ad}X)_{ij}$ for all $X$, where $B$ denotes the Killing form. Moreover $\operatorname{Ad}(k)A=U A U^{-1}$ entry by entry, where $U$ is the matrix of $\operatorname{Ad}(k^{-1})$ in this basis.

**Proof.** Represent each of the indicated linear forms in the invariant complement to the right radical. Both sides of the proposed identity have entries in this complement. On applying $B(X,-)$, the left side becomes the matrix of $\operatorname{ad}(\operatorname{Ad}(k^{-1})X)$. Conjugacy of the adjoint endomorphisms gives the right side. Injectivity on the complement proves the formula. $\square$
