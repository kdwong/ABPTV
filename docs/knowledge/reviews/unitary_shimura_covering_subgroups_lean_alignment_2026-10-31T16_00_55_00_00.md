---
agent: alignment-verifier
node_id: unitary_shimura.covering_subgroups
repository: langlands
declaration: Langlands.RealCoveringGroups.preimage_proj_isCoveringMap
classification: aligned
created_at: "2026-10-31T16:00:55+00:00"
---

# Lean Alignment Review: unitary_shimura.covering_subgroups

```yaml
agent: alignment-verifier
node_id: unitary_shimura.covering_subgroups
repository: langlands
declaration: Langlands.RealCoveringGroups.preimage_proj_isCoveringMap
classification: aligned
evidence:
- markdown: Groups E and G with supplied topologies and a surjective central double
    cover p.
  lean: "C : RealCoveringGroup.AlgebraicDoubleCover G E; [TopologicalSpace G] [TopologicalSpace\
    \ E]; hp : IsCoveringMap (C.proj : E \u2192 G)."
  note: Ma's existing structure supplies exactly surjectivity and the distinguished
    two-element central kernel. No Lie, closedness, or continuity-of-group-operations
    hypotheses are added.
- markdown: The inverse image of H, with its subspace topology, maps to H by the restricted
    projection.
  lean: "C.preimage H and C.proj.subgroupComap H; result IsCoveringMap (C.proj.subgroupComap\
    \ H : C.preimage H \u2192 H)."
  note: The existing subgroup subtypes carry the required subspace topologies; the
    proof is Mathlib IsCoveringMap.restrictPreimage.
- markdown: The restricted projection is surjective and its kernel is represented
    by 1 and epsilon.
  lean: The companion linked declarations preimage_proj_surjective and preimage_proj_kernel_iff
    state Function.Surjective (C.proj.subgroupComap H) and the literal kernel equivalence
    with 1 or C.z.
  note: This is a review of the entry's three-declaration family. The selected declaration
    supplies the covering clause; the other two supply the remaining clauses.
risks:
- This source-level alignment review does not certify compilation or axioms; the parent
  agent must provide that evidence.
- No smooth Lie-group structure or real-points identification is constructed by these
  declarations.
recommendation: Accept source alignment of the linked three-declaration family with
  the complete written proposition, subject to the parent's separate compiler checks.
```
