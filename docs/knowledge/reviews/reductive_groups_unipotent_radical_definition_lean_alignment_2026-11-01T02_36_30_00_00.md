---
agent: alignment-verifier
node_id: reductive_groups.unipotent_radical_definition
repository: langlands
declaration: Langlands.ReductiveGroups.IsUnipotentAlgebraicGroup
classification: aligned
created_at: "2026-11-01T02:36:30+00:00"
---

# Lean Alignment Review: reductive_groups.unipotent_radical_definition

```yaml
agent: alignment-verifier
node_id: reductive_groups.unipotent_radical_definition
repository: langlands
declaration: Langlands.ReductiveGroups.IsUnipotentAlgebraicGroup
classification: aligned
evidence:
- markdown: Every nonzero finite-dimensional rational representation has a nonzero
    fixed vector.
  lean: IsUnipotentAlgebraicGroup
  note: The existing Comodule over the canonical group-derived coordinate Hopf algebra
    satisfies coaction v = v tensor 1 for a nonzero vector; the finite vector spaces
    are existing FGModuleCat objects.
- markdown: The radical is greatest among smooth geometrically connected closed normal
    unipotent subgroup schemes.
  lean: IsSmoothConnectedUnipotentSubgroup; IsUnipotentRadical and its four consequences
  note: Closedness and the original subgroup law are retained. Normality is tested
    on every test-scheme point group; uniqueness follows from greatestness.
risks:
- The predicate does not assert existence of the radical, base-change compatibility,
  or algebraicity of an arbitrary supplied ambient group object. The notation application
  supplies the actual Borel ambient group.
recommendation: Accept the stated conditional definitions and companion comparisons
  only; leave the explicit existence and comparison theorem goals staged.
```
