---
agent: alignment-verifier
node_id: unitary_shimura.split_real_group_definition
repository: langlands
declaration: Langlands.RealCoveringGroups.IsSplitSimplyConnectedAlmostSimpleRealGroup
classification: aligned
created_at: "2026-11-01T01:43:48+00:00"
---

# Lean Alignment Review: unitary_shimura.split_real_group_definition

```yaml
agent: alignment-verifier
node_id: unitary_shimura.split_real_group_definition
repository: langlands
declaration: Langlands.RealCoveringGroups.IsSplitSimplyConnectedAlmostSimpleRealGroup
classification: aligned
evidence:
- markdown: The definition, propositions and proof of unitary_shimura.split_real_group_definition
  lean: Langlands.RealCoveringGroups.IsSplitSimplyConnectedAlmostSimpleRealGroup and
    the listed companion declarations
  note: All three algebraic assumptions apply to one original smooth geometrically
    connected real group scheme and its actual complexification.
risks:
- Canonical real-point manifold construction and unproved existence or algebraic-to-analytic
  comparison theorems are outside these constituent statements.
recommendation: Accept within the explicit scope; keep the full ABPTV notation entry
  staged.
```
