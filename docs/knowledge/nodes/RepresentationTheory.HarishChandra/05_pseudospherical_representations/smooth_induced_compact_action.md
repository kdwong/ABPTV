---
id: unitary_shimura.smooth_induced_compact_action
title: Smoothness of the compact action on induced functions
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.smooth_compact_realization
- unitary_shimura.smooth_locally_finite
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.SmoothInducedCompactAction
  declarations:
  - Langlands.RealCoveringGroups.isSmoothLocallyFinite_smoothFiniteCoinduced
verification:
  alignment: pending
---

# Smoothness of the compact action on induced functions

**Theorem.** Let \(G\) and \(K\) be Lie groups and let \(i:K\to G\)
be a smooth homomorphism. Let \(B\) be a monoid with a homomorphism
\(\phi:B\to G\) and a finite-dimensional complex representation on
\(V\). The right translation action of \(K\) on the
[[node:unitary_shimura.smooth_compact_realization|smooth \(K\)-finite \(B\)-equivariant functions]]
from \(G\) to \(V\) is smooth locally finite.

**Proof.** Every vector lies in a finite-dimensional invariant
subspace of the equivariant function space by \(K\)-finiteness.
Intersect that subspace with the space of smooth functions and
call the resulting subspace \(S\). For \(x\in G\) and a coordinate
functional \(\ell\) on \(V\), define a linear functional on \(S\)
by \(f\mapsto \ell(f(x))\). These functionals separate the points
of \(S\), so they span the dual of \(S\). For every \(f\in S\), the
composite of the orbit map of \(f\) with this functional is the
smooth function \(k\mapsto\ell(f(xi(k)))\). It follows that all
coordinates of the orbit map in a basis of \(S\) are smooth.
\(\square\)
