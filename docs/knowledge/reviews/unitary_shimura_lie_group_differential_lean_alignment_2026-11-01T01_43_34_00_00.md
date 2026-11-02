---
agent: alignment-verifier
node_id: unitary_shimura.lie_group_differential
repository: langlands
declaration: Langlands.RealCoveringGroups.mfderiv_mulAut_map_lie
classification: aligned
created_at: "2026-11-01T01:43:34+00:00"
---

# Lean Alignment Review: unitary_shimura.lie_group_differential

```yaml
agent: alignment-verifier
node_id: unitary_shimura.lie_group_differential
repository: langlands
declaration: Langlands.RealCoveringGroups.mfderiv_mulAut_map_lie
classification: aligned
evidence:
- markdown: The definition, propositions and proof of unitary_shimura.lie_group_differential
  lean: Langlands.RealCoveringGroups.mfderiv_mulAut_map_lie and the listed companion
    declarations
  note: The derivative is the actual manifold derivative and preserves the existing
    tangent bracket. The Cartan comparison retains group involutivity.
risks:
- Canonical real-point manifold construction and unproved existence or algebraic-to-analytic
  comparison theorems are outside these constituent statements.
recommendation: Accept within the explicit scope; keep the full ABPTV notation entry
  staged.
```
