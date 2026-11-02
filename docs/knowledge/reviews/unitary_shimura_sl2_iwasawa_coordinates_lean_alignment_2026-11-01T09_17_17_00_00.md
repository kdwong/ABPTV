---
agent: alignment-verifier
node_id: unitary_shimura.sl2_iwasawa_coordinates
repository: langlands
declaration: Langlands.RealCoveringGroups.sl2_iwasawa_decomposition
classification: aligned
created_at: "2026-11-01T09:17:17+00:00"
---

# Lean Alignment Review: unitary_shimura.sl2_iwasawa_coordinates

```yaml
agent: alignment-verifier
node_id: unitary_shimura.sl2_iwasawa_coordinates
repository: langlands
declaration: Langlands.RealCoveringGroups.sl2_iwasawa_decomposition
classification: aligned
evidence:
- markdown: Let g ... in SL2(R).
  lean: '(g : RealCoveringGroup.RealSL 2)'
  note: The theorem concerns each matrix in the existing real special linear group.
- markdown: g=R(z)A(t)N(x)
  lean: g = sl2CircleRotation (sl2IwasawaAngle g) * sl2Diagonal (sl2IwasawaLogRadius
    g) * sl2Unipotent (sl2IwasawaUnipotentParameter g)
  note: The actual factor order and the specified coordinate functions agree with
    the written decomposition; their literal definitions and continuity are covered
    by the independent whole-node review.
risks:
- This matrix factorization does not construct a connected covering group or integrate
  a root Lie homomorphism.
- The group-level coroot comparison at the negative real torus component remains separate.
recommendation: Accept the actual continuous Iwasawa coordinate theorem and preserve
  the stated covering, integration, and negative-component limitations.
```
