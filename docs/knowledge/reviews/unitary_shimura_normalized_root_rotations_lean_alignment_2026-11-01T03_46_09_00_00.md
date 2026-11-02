---
agent: alignment-verifier
node_id: unitary_shimura.normalized_root_rotations
repository: langlands
declaration: Langlands.RealCoveringGroups.IsNormalizedRootRotation
classification: aligned
created_at: "2026-11-01T03:46:09+00:00"
---

# Lean Alignment Review: unitary_shimura.normalized_root_rotations

```yaml
agent: alignment-verifier
node_id: unitary_shimura.normalized_root_rotations
repository: langlands
declaration: Langlands.RealCoveringGroups.IsNormalizedRootRotation
classification: aligned
evidence:
- markdown: The complete stated definitions and accompanying propositions of unitary_shimura.normalized_root_rotations
  lean: Langlands.RealCoveringGroups.rootCompactGenerator; Langlands.RealCoveringGroups.rootCompactGenerator_eq_mfderiv;
    Langlands.RealCoveringGroups.rootCompactGenerator_reverse; Langlands.RealCoveringGroups.IsNormalizedRootRotation;
    Langlands.RealCoveringGroups.IsNormalizedRootRotation.map_neg; Langlands.RealCoveringGroups.IsNormalizedRootRotation.reverse_one_parameter;
    Langlands.RealCoveringGroups.IsNormalizedRootRotation.mfderiv_rootCompactGenerator;
    Langlands.RealCoveringGroups.rootCoverElement; Langlands.RealCoveringGroups.rootCoverElement_coe;
    Langlands.RealCoveringGroups.rootCoverElement_reverse
  note: The tangent vector is the actual curve derivative with explicit transport
    to the identity. Its endpoint at pi is the actual prescribed root element, with
    membership in the original inverse-image subgroup. Chain rule, reversal and inversion
    are proved; no arbitrary lift is substituted.
risks:
- Acceptance is limited to the stated conditional scope. Geometric existence, integration,
  canonical-coroot comparison, period, root-length, Weyl-invariance, compact-extension
  and disconnected linear-group assertions remain staged unless separately proved.
recommendation: Accept the listed conditional definitions and proved elementary comparisons
  only; retain all separated source theorem goals and the unformalized metaplectic
  definition as staged.
```
