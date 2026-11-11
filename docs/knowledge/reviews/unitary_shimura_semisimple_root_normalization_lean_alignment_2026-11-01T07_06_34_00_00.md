---
agent: alignment-verifier
node_id: unitary_shimura.semisimple_root_normalization
repository: langlands
declaration: Langlands.RealCoveringGroups.cartan_root_hom_H_eq_coroot
classification: aligned
created_at: "2026-11-01T07:06:34+00:00"
---

# Lean Alignment Review: unitary_shimura.semisimple_root_normalization

```yaml
agent: alignment-verifier
node_id: unitary_shimura.semisimple_root_normalization
repository: langlands
declaration: Langlands.RealCoveringGroups.cartan_root_hom_H_eq_coroot
classification: aligned
evidence:
- markdown: Every such normalized homomorphism has this canonical diagonal image.
  lean: "\u03C6 sl2H = (IsKilling.coroot \u03B1.1 : L)"
  note: The conclusion uses the original matrix H and existing canonical coroot in
    the abstract target L.
- markdown: carrying E into the actual alpha root eigenspace, and intertwining negative
    transpose with vartheta
  lean: "(he : \u03C6 sl2E \u2208 weightSpace L (\u03B1.1 : a \u2192 \u211D)) (h\u03C4\
    \ : \u2200 X, \u03C6 (sl2NegativeTranspose X) = \u03D1 (\u03C6 X))"
  note: The actual root eigenspace and involution compatibility are retained.
- markdown: vartheta(H)=-H for every H in a
  lean: "(ha : \u2200 h : a, \u03D1 (h : L) = -(h : L))"
  note: Negation on the specified Cartan subalgebra is explicit.
risks:
- The result is within the explicitly stated splitting nondegenerate-Killing scope;
  it is not a general reductive comparison.
recommendation: Accept the public abstract canonical-coroot comparison, retaining
  the node's explicit semisimple boundary.
```
