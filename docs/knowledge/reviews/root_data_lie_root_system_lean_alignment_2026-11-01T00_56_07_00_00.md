---
agent: alignment-verifier
node_id: root_data.lie_root_system
repository: langlands
declaration: Langlands.RootData.lieRoot_weyl_evaluation
classification: aligned
created_at: "2026-11-01T00:56:07+00:00"
---

# Lean Alignment Review: root_data.lie_root_system

```yaml
agent: alignment-verifier
node_id: root_data.lie_root_system
repository: langlands
declaration: Langlands.RootData.lieRoot_weyl_evaluation
classification: aligned
evidence:
- markdown: Definitions, theorem statement, proof, and scope paragraph of root_data.lie_root_system
  lean: Langlands.RootData.lieRoot_weyl_evaluation and the other declarations listed
    in the same node
  note: Canonical Lie roots satisfy the eigen equations. The actual Weyl action evaluates
    by the contravariant coweight map, whose inverse is the conventional Cartan action.
risks:
- No existence of new Cartan involutions or Borel subgroups, and no algebraic-to-analytic
  group identification, is asserted.
recommendation: Accept the linked constituent within its explicit scope; retain the
  broad ABPTV notation entry as staged.
```
