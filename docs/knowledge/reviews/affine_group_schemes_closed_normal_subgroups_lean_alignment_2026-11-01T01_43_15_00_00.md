---
agent: alignment-verifier
node_id: affine_group_schemes.closed_normal_subgroups
repository: langlands
declaration: Langlands.AlgebraicGeometry.baseChangeSubgroupIso
classification: aligned
created_at: "2026-11-01T01:43:15+00:00"
---

# Lean Alignment Review: affine_group_schemes.closed_normal_subgroups

```yaml
agent: alignment-verifier
node_id: affine_group_schemes.closed_normal_subgroups
repository: langlands
declaration: Langlands.AlgebraicGeometry.baseChangeSubgroupIso
classification: aligned
evidence:
- markdown: The definition, propositions and proof of affine_group_schemes.closed_normal_subgroups
  lean: Langlands.AlgebraicGeometry.baseChangeSubgroupIso and the listed companion
    declarations
  note: The comparison is Subobject.underlyingIso for the actual pulled-back inclusion,
    using the existing preservation proof.
risks:
- Canonical real-point manifold construction and unproved existence or algebraic-to-analytic
  comparison theorems are outside these constituent statements.
recommendation: Accept within the explicit scope; keep the full ABPTV notation entry
  staged.
```
