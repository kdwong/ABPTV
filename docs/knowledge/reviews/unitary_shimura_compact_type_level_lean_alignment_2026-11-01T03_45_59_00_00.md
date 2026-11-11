---
agent: alignment-verifier
node_id: unitary_shimura.compact_type_level
repository: langlands
declaration: Langlands.RealCoveringGroups.HasCompactTypeLevelAtMost
classification: aligned
created_at: "2026-11-01T03:45:59+00:00"
---

# Lean Alignment Review: unitary_shimura.compact_type_level

```yaml
agent: alignment-verifier
node_id: unitary_shimura.compact_type_level
repository: langlands
declaration: Langlands.RealCoveringGroups.HasCompactTypeLevelAtMost
classification: aligned
evidence:
- markdown: The complete stated definitions and accompanying propositions of unitary_shimura.compact_type_level
  lean: Langlands.RealCoveringGroups.HasRepresentationLevelAtMost; Langlands.RealCoveringGroups.HasRepresentationLevelAtMost.mono;
    Langlands.RealCoveringGroups.hasRepresentationLevelAtMost_iff_of_equiv; Langlands.RealCoveringGroups.hasRepresentationLevelAtMost_iff_of_sign;
    Langlands.RealCoveringGroups.HasCompactTypeLevelAtMost; Langlands.RealCoveringGroups.hasCompactTypeLevelAtMost_mk;
    Langlands.RealCoveringGroups.HasCompactTypeLevelAtMost.mono; Langlands.RealCoveringGroups.hasCompactTypeLevelAtMost_iff_of_sign;
    Langlands.RealCoveringGroups.HasCompactTypeLevelAtMost.one_of_half; Langlands.RealCoveringGroups.HasCompactTypeLevelAtMost.two_of_one
  note: Nonnegative real bounds quantify all complex eigenvalues of the actual imaginary
    differential. Existing representation isomorphisms preserve the predicate, which
    descends to the existing CompactType quotient; independent sign changes and monotone
    thresholds are proved.
risks:
- Acceptance is limited to the stated conditional scope. Geometric existence, integration,
  canonical-coroot comparison, period, root-length, Weyl-invariance, compact-extension
  and disconnected linear-group assertions remain staged unless separately proved.
recommendation: Accept the listed conditional definitions and proved elementary comparisons
  only; retain all separated source theorem goals and the unformalized metaplectic
  definition as staged.
```
