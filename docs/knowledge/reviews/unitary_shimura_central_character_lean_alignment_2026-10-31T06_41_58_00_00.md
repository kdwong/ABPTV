---
agent: alignment-verifier
node_id: unitary_shimura.central_character
repository: langlands
declaration: Langlands.RealCoveringGroups.HasCentralCharacter
classification: aligned
created_at: "2026-10-31T06:41:58+00:00"
---

# Lean Alignment Review: unitary_shimura.central_character

```yaml
agent: alignment-verifier
node_id: unitary_shimura.central_character
repository: langlands
declaration: Langlands.RealCoveringGroups.HasCentralCharacter
classification: aligned
evidence:
- markdown: Let \(E\) be a group, let \(V\) be a complex vector space
  lean: "variable {E V : Type*} [Group E] [AddCommGroup V] [Module \u2102 V]; \u03C1\
    \ : Representation \u2102 E V"
  note: The group, complex vector space, and given representation have precisely the
    stated scope.
- markdown: \(\chi:Z(E)\to\mathbb C^\times\) be a group homomorphism.
  lean: "\u03C7 : Subgroup.center E \u2192* \u2102\u02E3"
  note: The domain is the actual center and the codomain is the multiplicative group
    of nonzero complex scalars.
- markdown: \rho(z)v=\chi(z)v
  lean: "\u2200 (z : Subgroup.center E) (v : V), \u03C1 (z : E) v = (\u03C7 z : \u2102\
    ) \u2022 v"
  note: The definition is the universally quantified scalar-action identity itself;
    it does not substitute a character-trace condition.
- markdown: This definition does not require irreducibility or finite dimension.
  lean: "def HasCentralCharacter (\u03C1 : Representation \u2102 E V) (\u03C7 : Subgroup.center\
    \ E \u2192* \u2102\u02E3) : Prop"
  note: No irreducibility, finiteness, finite-dimensionality, or nontriviality hypothesis
    occurs in the supplied definition and its variable context.
risks: []
recommendation: Accept the alignment and retain the scalar-action definition.
```
