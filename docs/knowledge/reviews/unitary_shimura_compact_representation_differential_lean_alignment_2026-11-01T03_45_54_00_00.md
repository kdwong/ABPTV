---
agent: alignment-verifier
node_id: unitary_shimura.compact_representation_differential
repository: langlands
declaration: Langlands.RealCoveringGroups.finiteRepresentationDifferential
classification: aligned
created_at: "2026-11-01T03:45:54+00:00"
---

# Lean Alignment Review: unitary_shimura.compact_representation_differential

```yaml
agent: alignment-verifier
node_id: unitary_shimura.compact_representation_differential
repository: langlands
declaration: Langlands.RealCoveringGroups.finiteRepresentationDifferential
classification: aligned
evidence:
- markdown: The complete stated definitions and accompanying propositions of unitary_shimura.compact_representation_differential
  lean: Langlands.RealCoveringGroups.finiteRepresentationDifferential; Langlands.RealCoveringGroups.finiteRepresentationDifferential_apply;
    Langlands.RealCoveringGroups.complexifiedFiniteRepresentationDifferential; Langlands.RealCoveringGroups.complexifiedFiniteRepresentationDifferential_tmul;
    Langlands.RealCoveringGroups.imaginaryFiniteRepresentationDifferential; Langlands.RealCoveringGroups.imaginaryFiniteRepresentationDifferential_apply;
    Langlands.RealCoveringGroups.finiteRepresentationDifferential_intertwines; Langlands.RealCoveringGroups.imaginaryFiniteRepresentationDifferential_intertwines;
    Langlands.RealCoveringGroups.imaginaryFiniteRepresentationDifferential_neg
  note: The operator is obtained from the actual finiteOrbitDerivative; its complexification
    is the existing tensor lift, with proved evaluation and intertwiner naturality.
    No supplied Lie action or topology on the full representation space is introduced.
risks:
- Acceptance is limited to the stated conditional scope. Geometric existence, integration,
  canonical-coroot comparison, period, root-length, Weyl-invariance, compact-extension
  and disconnected linear-group assertions remain staged unless separately proved.
recommendation: Accept the listed conditional definitions and proved elementary comparisons
  only; retain all separated source theorem goals and the unformalized metaplectic
  definition as staged.
```
