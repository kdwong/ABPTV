---
agent: alignment-verifier
node_id: unitary_shimura.central_double_cover_definition
repository: langlands
declaration: Langlands.RealCoveringGroups.IsLieGroupDoubleCover
classification: aligned
created_at: "2026-11-01T01:43:38+00:00"
---

# Lean Alignment Review: unitary_shimura.central_double_cover_definition

```yaml
agent: alignment-verifier
node_id: unitary_shimura.central_double_cover_definition
repository: langlands
declaration: Langlands.RealCoveringGroups.IsLieGroupDoubleCover
classification: aligned
evidence:
- markdown: The definition, propositions and proof of unitary_shimura.central_double_cover_definition
  lean: Langlands.RealCoveringGroups.IsLieGroupDoubleCover and the listed companion
    declarations
  note: The actual Ma projection is a covering map and smooth for supplied finite-dimensional
    real Lie groups. Restriction retains the original kernel element and genuine convention.
risks:
- Canonical real-point manifold construction and unproved existence or algebraic-to-analytic
  comparison theorems are outside these constituent statements.
recommendation: Accept within the explicit scope; keep the full ABPTV notation entry
  staged.
```
