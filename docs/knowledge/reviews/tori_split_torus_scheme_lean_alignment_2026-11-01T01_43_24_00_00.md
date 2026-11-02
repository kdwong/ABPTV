---
agent: alignment-verifier
node_id: tori.split_torus_scheme
repository: langlands
declaration: Langlands.Tori.IsSplitTorus
classification: aligned
created_at: "2026-11-01T01:43:24+00:00"
---

# Lean Alignment Review: tori.split_torus_scheme

```yaml
agent: alignment-verifier
node_id: tori.split_torus_scheme
repository: langlands
declaration: Langlands.Tori.IsSplitTorus
classification: aligned
evidence:
- markdown: The definition, propositions and proof of tori.split_torus_scheme
  lean: Langlands.Tori.IsSplitTorus and the listed companion declarations
  note: A bundled finite free integer lattice and an actual isomorphism to the existing
    splitTorusOver give the literal split-torus definition. The coordinate bridge
    is only the proved direction.
risks:
- Canonical real-point manifold construction and unproved existence or algebraic-to-analytic
  comparison theorems are outside these constituent statements.
recommendation: Accept within the explicit scope; keep the full ABPTV notation entry
  staged.
```
