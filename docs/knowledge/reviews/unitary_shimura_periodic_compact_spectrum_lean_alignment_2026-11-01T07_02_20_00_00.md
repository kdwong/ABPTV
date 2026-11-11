---
agent: alignment-verifier
node_id: unitary_shimura.periodic_compact_spectrum
repository: langlands
declaration: Langlands.RealCoveringGroups.periodic_imaginary_differential_eigenvalue
classification: aligned
created_at: "2026-11-01T07:02:20+00:00"
---

# Lean Alignment Review: unitary_shimura.periodic_compact_spectrum

```yaml
agent: alignment-verifier
node_id: unitary_shimura.periodic_compact_spectrum
repository: langlands
declaration: Langlands.RealCoveringGroups.periodic_imaginary_differential_eigenvalue
classification: aligned
evidence:
- markdown: Let V be a finite-dimensional complex vector space, and let mu be a smooth
    representation
  lean: "(hV : Module.Finite \u2102 V) (\u03C1 : Representation \u2102 K V) (h\u03C1\
    \ : IsSmoothFiniteRepresentation (I := I) hV \u03C1)"
  note: The representation and its finite-dimensional smoothness are the actual supplied
    representation, not a separate infinitesimal action.
- markdown: Suppose T>0 and gamma(T)=1
  lean: "(T : \u211D) (hT : 0 < T) (hperiod : \u03B3 T = 1)"
  note: The actual period remains an explicit hypothesis.
- markdown: For every eigenvalue lambda in C of dmu(iX)
  lean: "(hz : (imaginaryFiniteRepresentationDifferential hV \u03C1 h\u03C1 (rootCompactGenerator\
    \ (I := I) \u03B3 h0)).HasEigenvalue z)"
  note: Both the imaginary differential and the tangent generator refer to the actual
    representation and actual curve. The eigenvalue is complex.
- markdown: there exists n in Z such that lambda = 2 pi n / T
  lean: "\u2203 n : \u2124, z = (2 * (Real.pi : \u2102) * n) / (T : \u2102)"
  note: The conclusion has the stated normalization and integer quantifier.
risks:
- The actual periods of normalized rank-one rotations are not constructed by this
  theorem.
- Half-integral means n/2; no oddness or genuineness conclusion is asserted.
recommendation: Accept the periodicity theorem in its explicit conditional scope;
  retain construction of root-rotation periods as a separate theorem obligation.
```
