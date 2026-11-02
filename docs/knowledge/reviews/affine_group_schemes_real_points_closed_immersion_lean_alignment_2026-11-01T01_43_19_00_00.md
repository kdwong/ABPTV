---
agent: alignment-verifier
node_id: affine_group_schemes.real_points_closed_immersion
repository: langlands
declaration: Langlands.AlgebraicGeometry.isClosedEmbedding_realPoints_closedImmersion
classification: aligned
created_at: "2026-11-01T01:43:19+00:00"
---

# Lean Alignment Review: affine_group_schemes.real_points_closed_immersion

```yaml
agent: alignment-verifier
node_id: affine_group_schemes.real_points_closed_immersion
repository: langlands
declaration: Langlands.AlgebraicGeometry.isClosedEmbedding_realPoints_closedImmersion
classification: aligned
evidence:
- markdown: The definition, propositions and proof of affine_group_schemes.real_points_closed_immersion
  lean: Langlands.AlgebraicGeometry.isClosedEmbedding_realPoints_closedImmersion and
    the listed companion declarations
  note: The actual closed immersion gives the exact kernel zero locus and a closed
    embedding for the existing evaluation topology. Only the target is assumed affine.
risks:
- Canonical real-point manifold construction and unproved existence or algebraic-to-analytic
  comparison theorems are outside these constituent statements.
recommendation: Accept within the explicit scope; keep the full ABPTV notation entry
  staged.
```
