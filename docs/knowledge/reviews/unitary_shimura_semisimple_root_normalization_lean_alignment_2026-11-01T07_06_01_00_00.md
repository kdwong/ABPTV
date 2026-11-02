---
agent: alignment-verifier
node_id: unitary_shimura.semisimple_root_normalization
repository: langlands
declaration: Langlands.RealCoveringGroups.cartan_root_generator_eq_or_eq_neg
classification: aligned
created_at: "2026-11-01T07:06:01+00:00"
---

# Lean Alignment Review: unitary_shimura.semisimple_root_normalization

```yaml
agent: alignment-verifier
node_id: unitary_shimura.semisimple_root_normalization
repository: langlands
declaration: Langlands.RealCoveringGroups.cartan_root_generator_eq_or_eq_neg
classification: aligned
evidence:
- markdown: The compact generators of any two such homomorphisms differ by at most
    sign.
  lean: "normalizedRootGenerator \u03C8 = normalizedRootGenerator \u03C6 \u2228 normalizedRootGenerator\
    \ \u03C8 = -normalizedRootGenerator \u03C6"
  note: This is the literal sign alternative on the original compact generators.
- markdown: For every nonzero root alpha
  lean: "(\u03B1 : a.root)"
  note: Both maps concern the same existing nonzero root.
- markdown: nonzero Lie homomorphism ... E into the actual alpha root eigenspace ...
    intertwining negative transpose
  lean: "(h\u03C6 : \u03C6 \u2260 0) (h\u03C8 : \u03C8 \u2260 0) (he\u03C6 : \u03C6\
    \ sl2E \u2208 weightSpace L (\u03B1.1 : a \u2192 \u211D)) (he\u03C8 : \u03C8 sl2E\
    \ \u2208 weightSpace L (\u03B1.1 : a \u2192 \u211D))"
  note: The two actual nonzero maps retain the same root-space and involution compatibility
    hypotheses.
risks:
- No integration or uniqueness statement for rank-one group maps follows merely from
  this Lie-algebra sign comparison.
recommendation: Accept the abstract sign comparison as a proper semisimple constituent;
  retain integration and reductive comparisons as separate obligations.
```
