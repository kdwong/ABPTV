---
agent: alignment-verifier
node_id: reductive_groups.geometric_borel_definition
repository: langlands
declaration: Langlands.ReductiveGroups.IsGeometricBorelSubgroup
classification: aligned
created_at: "2026-11-01T00:55:57+00:00"
---

# Lean Alignment Review: reductive_groups.geometric_borel_definition

```yaml
agent: alignment-verifier
node_id: reductive_groups.geometric_borel_definition
repository: langlands
declaration: Langlands.ReductiveGroups.IsGeometricBorelSubgroup
classification: aligned
evidence:
- markdown: Definitions, theorem statement, proof, and scope paragraph of reductive_groups.geometric_borel_definition
  lean: Langlands.ReductiveGroups.IsGeometricBorelSubgroup and the other declarations
    listed in the same node
  note: Maximality includes the smooth connected solvable subgroup condition and the
    ambient algebraic condition. Actual base change ranges over all subgroups over
    the specified algebraic closure.
risks:
- No existence of new Cartan involutions or Borel subgroups, and no algebraic-to-analytic
  group identification, is asserted.
recommendation: Accept the linked constituent within its explicit scope; retain the
  broad ABPTV notation entry as staged.
```
