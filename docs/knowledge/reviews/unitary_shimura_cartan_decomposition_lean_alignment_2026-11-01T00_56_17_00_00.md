---
agent: alignment-verifier
node_id: unitary_shimura.cartan_decomposition
repository: langlands
declaration: Langlands.RealCoveringGroups.involution_eigenspaces_isCompl
classification: aligned
created_at: "2026-11-01T00:56:17+00:00"
---

# Lean Alignment Review: unitary_shimura.cartan_decomposition

```yaml
agent: alignment-verifier
node_id: unitary_shimura.cartan_decomposition
repository: langlands
declaration: Langlands.RealCoveringGroups.involution_eigenspaces_isCompl
classification: aligned
evidence:
- markdown: Definitions, theorem statement, proof, and scope paragraph of unitary_shimura.cartan_decomposition
  lean: Langlands.RealCoveringGroups.involution_eigenspaces_isCompl and the other
    declarations listed in the same node
  note: The two eigenspaces are complementary; finite-dimensional Killing orthogonality
    and semisimple Cartan signs have their stated additional hypotheses.
risks:
- No existence of new Cartan involutions or Borel subgroups, and no algebraic-to-analytic
  group identification, is asserted.
recommendation: Accept the linked constituent within its explicit scope; retain the
  broad ABPTV notation entry as staged.
```
