---
agent: alignment-verifier
node_id: unitary_shimura.hermitian_harish_chandra_modules
repository: langlands
declaration: Langlands.RealCoveringGroups.IsHermitianHarishChandraModule
classification: aligned
created_at: "2026-11-01T01:43:43+00:00"
---

# Lean Alignment Review: unitary_shimura.hermitian_harish_chandra_modules

```yaml
agent: alignment-verifier
node_id: unitary_shimura.hermitian_harish_chandra_modules
repository: langlands
declaration: Langlands.RealCoveringGroups.IsHermitianHarishChandraModule
classification: aligned
evidence:
- markdown: The definition, propositions and proof of unitary_shimura.hermitian_harish_chandra_modules
  lean: Langlands.RealCoveringGroups.IsHermitianHarishChandraModule and the listed
    companion declarations
  note: The full existing Harish-Chandra predicate is combined with the existing invariant
    Hermitian form and nondegeneracy. Positivity and unitarizability are compared
    explicitly.
risks:
- Canonical real-point manifold construction and unproved existence or algebraic-to-analytic
  comparison theorems are outside these constituent statements.
recommendation: Accept within the explicit scope; keep the full ABPTV notation entry
  staged.
```
