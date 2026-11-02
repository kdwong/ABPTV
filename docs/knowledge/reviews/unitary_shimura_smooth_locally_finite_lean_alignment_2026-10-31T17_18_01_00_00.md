---
agent: alignment-verifier
node_id: unitary_shimura.smooth_locally_finite
repository: langlands
declaration: Langlands.RealCoveringGroups.IsSmoothLocallyFinite
classification: aligned
created_at: "2026-10-31T17:18:01+00:00"
---

# Lean Alignment Review: unitary_shimura.smooth_locally_finite

```yaml
agent: alignment-verifier
node_id: unitary_shimura.smooth_locally_finite
repository: langlands
declaration: Langlands.RealCoveringGroups.IsSmoothLocallyFinite
classification: aligned
evidence:
- markdown: Every vector lies in a finite-dimensional invariant complex subspace whose
    every orbit map is smooth.
  lean: "IsSmoothLocallyFinite quantifies S : Subrepresentation \u03C1, membership\
    \ of the vector, Module.Finite \u2102 S.toSubmodule, and IsSmoothFiniteRepresentation\
    \ for S.toRepresentation."
  note: The actual invariant subspace and original action are retained. IsLocallyFinite
    is exactly the condition obtained by forgetting smoothness.
- markdown: The canonical finite-dimensional manifold structure is independent of
    the auxiliary norm and coordinates.
  lean: Private finiteNorm and finiteNormedSpace use existing induced structures along
    a finite-basis equivalence. finiteRealNormedSpace retains the original real Module;
    finiteNorm_eq_moduleTopology identifies the topology; isSmoothFiniteRepresentation_iff_contMDiff
    compares arbitrary compatible finite-dimensional norms by complex-linear equivalences.
  note: The original additive and scalar operations are preserved. Coordinate spaces
    occur only in private norm constructions, not as replacement public carriers.
- markdown: The actual orbit derivative is independent of the chosen finite-dimensional
    realization.
  lean: finiteOrbitDerivative is mfderiv of the actual orbit map at the identity.
    finiteOrbitDerivative_map proves transport under any complex-linear identification
    using the actual manifold chain rule.
  note: This proves derivative independence as well as smoothness independence, under
    the stated smoothness hypothesis. No topology is imposed on the full module.
- markdown: Admissibility means finite-dimensional intertwiner spaces from every smooth
    irreducible finite-dimensional compact type.
  lean: "IsAdmissible quantifies \u03C4 : FDRep \u2102 K, smoothness and Representation.IsIrreducible\
    \ of \u03C4.\u03C1, and Module.Finite \u2102 (Representation.IntertwiningMap \u03C4\
    .\u03C1 \u03C1)."
  note: The existing finite representation category and actual intertwiner spaces
    are used; discontinuous abstract representations are not included as compact types.
risks:
- This independent source review does not certify compilation or axioms; those remain
  separate parent-agent checks.
- Smooth local finiteness and admissibility alone do not imply differential compatibility
  or enveloping-algebra finite generation; those are retained in the complete Harish-Chandra
  condition.
recommendation: Accept source alignment of the eight linked declarations with the
  exact definitions and the norm and derivative comparisons.
```
