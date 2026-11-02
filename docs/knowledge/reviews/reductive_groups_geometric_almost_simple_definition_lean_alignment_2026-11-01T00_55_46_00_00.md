---
agent: alignment-verifier
node_id: reductive_groups.geometric_almost_simple_definition
repository: langlands
declaration: Langlands.ReductiveGroups.IsGeometricallyAlmostSimple
classification: aligned
created_at: "2026-11-01T00:55:46+00:00"
---

# Lean Alignment Review: reductive_groups.geometric_almost_simple_definition

```yaml
agent: alignment-verifier
node_id: reductive_groups.geometric_almost_simple_definition
repository: langlands
declaration: Langlands.ReductiveGroups.IsGeometricallyAlmostSimple
classification: aligned
evidence:
- markdown: Definitions, theorem statement, proof, and scope paragraph of reductive_groups.geometric_almost_simple_definition
  lean: Langlands.ReductiveGroups.IsGeometricallyAlmostSimple and the other declarations
    listed in the same node
  note: Semisimplicity and noncommutativity are retained. Only smooth connected closed
    normal subgroups are excluded; finite centers are permitted, and the geometric
    group is the actual pullback.
risks:
- No existence of new Cartan involutions or Borel subgroups, and no algebraic-to-analytic
  group identification, is asserted.
recommendation: Accept the linked constituent within its explicit scope; retain the
  broad ABPTV notation entry as staged.
```
