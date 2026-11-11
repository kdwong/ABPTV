---
agent: alignment-verifier
node_id: affine_group_schemes.closed_normal_subgroups
repository: langlands
declaration: Langlands.AlgebraicGeometry.baseChangeSubgroup
classification: aligned
created_at: "2026-11-01T00:55:35+00:00"
---

# Lean Alignment Review: affine_group_schemes.closed_normal_subgroups

```yaml
agent: alignment-verifier
node_id: affine_group_schemes.closed_normal_subgroups
repository: langlands
declaration: Langlands.AlgebraicGeometry.baseChangeSubgroup
classification: aligned
evidence:
- markdown: Definitions, theorem statement, proof, and scope paragraph of affine_group_schemes.closed_normal_subgroups
  lean: Langlands.AlgebraicGeometry.baseChangeSubgroup and the other declarations
    listed in the same node
  note: Actual closed inclusions and all-test normality use existing subobjects. Actual
    categorical pullback of the given inclusion is monic.
risks:
- No existence of new Cartan involutions or Borel subgroups, and no algebraic-to-analytic
  group identification, is asserted.
recommendation: Accept the linked constituent within its explicit scope; retain the
  broad ABPTV notation entry as staged.
```
