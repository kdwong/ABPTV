---
id: unitary_shimura.smooth_locally_finite_part
title: The Smooth Locally Finite Part
kind: proposition
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
  - RepresentationTheory.HarishChandra
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.smooth_locally_finite
  - unitary_shimura.finite_smooth_subrepresentation
lean:
  modules:
    - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.SmoothLocallyFinitePart
  declarations:
    - Langlands.RealCoveringGroups.smoothLocallyFinitePart
    - Langlands.RealCoveringGroups.isSmoothFiniteRepresentation_intertwiningMap_range
    - Langlands.RealCoveringGroups.map_mem_smoothLocallyFinitePart
    - Langlands.RealCoveringGroups.smoothLocallyFinitePartIntertwiningEquiv
    - Langlands.RealCoveringGroups.isSmoothLocallyFinite_smoothLocallyFinitePart
---

# The Smooth Locally Finite Part

Let \(K\) be a real Lie group acting on a complex vector space \(V\).
The **smooth locally finite part** \(V_{\mathrm{sf}}\) is the set of
vectors belonging to a finite-dimensional \(K\)-invariant subspace
on which the representation is smooth. Here smoothness is measured in
the usual finite-dimensional vector space topology.

**Proposition.** The space \(V_{\mathrm{sf}}\) is a smooth locally
finite subrepresentation of \(V\). Every intertwiner \(f:V\to W\)
restricts to an intertwiner \(V_{\mathrm{sf}}\to W_{\mathrm{sf}}\).
If \(f\) is injective, then \(f^{-1}(W_{\mathrm{sf}})=V_{\mathrm{sf}}\).
For each smooth finite-dimensional representation \(U\), inclusion
induces a linear isomorphism
\[
\operatorname{Hom}_K(U,V_{\mathrm{sf}})\simeq \operatorname{Hom}_K(U,V).
\]

**Proof.** A sum of two finite-dimensional smooth subrepresentations
is finite dimensional and smooth. This gives closure under addition.
Closure under scalar multiplication and the group action holds in each
subrepresentation. The image of a finite-dimensional smooth
subrepresentation under an intertwiner is smooth, since its orbit maps
are linear images of orbit maps in the source. This proves functoriality
and shows that every intertwiner from \(U\) factors uniquely through
\(V_{\mathrm{sf}}\). If \(f\) is injective and \(f(v)\) belongs to a
finite-dimensional smooth subrepresentation \(S\), then
\(f^{-1}(S)\) identifies with an invariant subspace of \(S\). It is
finite dimensional and its orbit maps are smooth by applying a linear
left inverse to the orbit maps in \(S\). Thus \(v\in V_{\mathrm{sf}}\).
\(\square\)

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/00_prerequisites/02_representations/smooth_locally_finite_part.md) includes supplementary proofs for this entry.
