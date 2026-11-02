---
agent: alignment-verifier
node_id: reductive_groups.split_maximal_torus_definition
repository: langlands
declaration: Langlands.ReductiveGroups.HasSplitMaximalTorus
classification: aligned
created_at: "2026-11-01T01:43:29+00:00"
---

# Lean Alignment Review: reductive_groups.split_maximal_torus_definition

```yaml
agent: alignment-verifier
node_id: reductive_groups.split_maximal_torus_definition
repository: langlands
declaration: Langlands.ReductiveGroups.HasSplitMaximalTorus
classification: aligned
evidence:
- markdown: The definition, propositions and proof of reductive_groups.split_maximal_torus_definition
  lean: Langlands.ReductiveGroups.HasSplitMaximalTorus and the listed companion declarations
  note: Closedness, ground-field splitness, and maximality among all torus subobjects
    after actual algebraic-closure base change are retained.
risks:
- Canonical real-point manifold construction and unproved existence or algebraic-to-analytic
  comparison theorems are outside these constituent statements.
recommendation: Accept within the explicit scope; keep the full ABPTV notation entry
  staged.
```
