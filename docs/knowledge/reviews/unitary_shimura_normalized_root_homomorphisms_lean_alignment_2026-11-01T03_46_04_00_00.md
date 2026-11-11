---
agent: alignment-verifier
node_id: unitary_shimura.normalized_root_homomorphisms
repository: langlands
declaration: Langlands.RealCoveringGroups.IsNormalizedRootHom
classification: aligned
created_at: "2026-11-01T03:46:04+00:00"
---

# Lean Alignment Review: unitary_shimura.normalized_root_homomorphisms

```yaml
agent: alignment-verifier
node_id: unitary_shimura.normalized_root_homomorphisms
repository: langlands
declaration: Langlands.RealCoveringGroups.IsNormalizedRootHom
classification: aligned
evidence:
- markdown: The complete stated definitions and accompanying propositions of unitary_shimura.normalized_root_homomorphisms
  lean: Langlands.RealCoveringGroups.sl2H; Langlands.RealCoveringGroups.sl2E; Langlands.RealCoveringGroups.sl2F;
    Langlands.RealCoveringGroups.sl2CompactGenerator; Langlands.RealCoveringGroups.sl2NegativeTranspose;
    Langlands.RealCoveringGroups.sl2_isSl2Triple; Langlands.RealCoveringGroups.sl2NegativeTranspose_H;
    Langlands.RealCoveringGroups.sl2NegativeTranspose_E; Langlands.RealCoveringGroups.sl2NegativeTranspose_F;
    Langlands.RealCoveringGroups.sl2NegativeTranspose_compactGenerator; Langlands.RealCoveringGroups.normalizedRootGenerator;
    Langlands.RealCoveringGroups.normalizedRootGenerator_eq; Langlands.RealCoveringGroups.normalizedRootGenerator_ne_zero;
    Langlands.RealCoveringGroups.IsNormalizedRootHom; Langlands.RealCoveringGroups.normalizedRootGenerator_cartan_fixed;
    Langlands.RealCoveringGroups.normalizedRootGenerator_mem_compact
  note: The existing concrete matrix sl2, its standard matrices, true weight spaces,
    actual compact inclusion derivative, and actual Cartan automorphism differential
    are retained. Full-ambient Killing nondegeneracy is not assumed; canonical-coroot
    comparison and existence remain separate.
risks:
- Acceptance is limited to the stated conditional scope. Geometric existence, integration,
  canonical-coroot comparison, period, root-length, Weyl-invariance, compact-extension
  and disconnected linear-group assertions remain staged unless separately proved.
recommendation: Accept the listed conditional definitions and proved elementary comparisons
  only; retain all separated source theorem goals and the unformalized metaplectic
  definition as staged.
```
