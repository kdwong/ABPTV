---
agent: alignment-verifier
node_id: unitary_shimura.pseudospherical_types
repository: langlands
declaration: Langlands.RealCoveringGroups.IsPseudosphericalMType
classification: aligned
created_at: "2026-11-01T03:46:14+00:00"
---

# Lean Alignment Review: unitary_shimura.pseudospherical_types

```yaml
agent: alignment-verifier
node_id: unitary_shimura.pseudospherical_types
repository: langlands
declaration: Langlands.RealCoveringGroups.IsPseudosphericalMType
classification: aligned
evidence:
- markdown: The complete stated definitions and accompanying propositions of unitary_shimura.pseudospherical_types
  lean: Langlands.RealCoveringGroups.IsNormalizedRootFamily; Langlands.RealCoveringGroups.compactRootVectors;
    Langlands.RealCoveringGroups.prescribedRootElements; Langlands.RealCoveringGroups.IsPseudosphericalMType;
    Langlands.RealCoveringGroups.IsPseudosphericalCompactType; Langlands.RealCoveringGroups.IsFineCompactType;
    Langlands.RealCoveringGroups.IsPetiteCompactType; Langlands.RealCoveringGroups.IsPseudosphericalCompactType.isFine;
    Langlands.RealCoveringGroups.IsFineCompactType.isPetite; Langlands.RealCoveringGroups.IsPseudosphericalRepresentation
  note: The family predicate identifies K, M and the Cartan with actual subgroup data,
    requires each actual normalized Lie homomorphism and compact rotation, and computes
    the operators and root elements from them. Definition4.9 adds no genuineness requirement,
    uses the existing compact-type quotient and actual injective compact intertwiner.
    The six retained source entries remain staged and are not certified by these conditional
    definitions.
risks:
- Acceptance is limited to the stated conditional scope. Geometric existence, integration,
  canonical-coroot comparison, period, root-length, Weyl-invariance, compact-extension
  and disconnected linear-group assertions remain staged unless separately proved.
recommendation: Accept the listed conditional definitions and proved elementary comparisons
  only; retain all separated source theorem goals and the unformalized metaplectic
  definition as staged.
```
