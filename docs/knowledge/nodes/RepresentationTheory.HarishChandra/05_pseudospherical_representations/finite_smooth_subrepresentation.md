---
id: unitary_shimura.finite_smooth_subrepresentation
title: Finite smooth subrepresentations containing finitely many vectors
kind: lemma
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.smooth_locally_finite
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.FiniteSmoothSubrepresentation
  declarations:
  - Langlands.RealCoveringGroups.isSmoothFiniteRepresentation_sup
  - Langlands.RealCoveringGroups.IsSmoothLocallyFinite.exists_finite_subrepresentation_containing_finset
verification:
  alignment: pending
---

# Finite smooth subrepresentations containing finitely many vectors

**Lemma.** Let \(K\) be a real Lie group acting complex linearly on
\(V\). If \(S,T\leq V\) are finite-dimensional invariant subspaces
with smooth actions, then \(S+T\) is finite dimensional and has a
smooth action.

**Proof.** The addition map \(S\oplus T\to S+T\) is equivariant and
surjective. Each orbit map in \(S+T\) is the sum of the two orbit maps
of a chosen preimage. It is smooth because linear maps between
finite-dimensional spaces are smooth. \(\square\)

**Corollary.** If the action on \(V\) is smooth locally finite, then
every finite subset of \(V\) lies in a single finite-dimensional
smooth invariant subspace.

**Proof.** For each vector choose a finite-dimensional smooth invariant
subspace containing it. The sum of the finitely many chosen subspaces
is finite dimensional and smooth by the lemma. \(\square\)
