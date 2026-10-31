---
agent: alignment-verifier
node_id: unitary_shimura.central_character_existence
repository: langlands
declaration: Langlands.RealCoveringGroups.exists_irreducible_has_central_character
classification: aligned
created_at: "2026-10-31T06:44:46+00:00"
---

# Lean Alignment Review: unitary_shimura.central_character_existence

```yaml
agent: alignment-verifier
node_id: unitary_shimura.central_character_existence
repository: langlands
declaration: Langlands.RealCoveringGroups.exists_irreducible_has_central_character
classification: aligned
evidence:
- markdown: Let \(E\) be a finite group
  lean: 'variable {E : Type*} [Group E]; theorem exists_irreducible_has_central_character
    [Finite E]'
  note: The group is arbitrary and finite; no abelian quotient or double-cover hypothesis
    is added.
- markdown: \(\chi:Z(E)\to\mathbb C^\times\) be a group homomorphism.
  lean: "(\u03C7 : Subgroup.center E \u2192* \u2102\u02E3)"
  note: The specified character has exactly the stated domain and codomain.
- markdown: There exists an irreducible representation of \(E\) on a finite-dimensional
    complex vector space
  lean: "\u2203 W : FDRep \u2102 E, Representation.IsIrreducible W.\u03C1 \u2227 HasCentralCharacter\
    \ W.\u03C1 \u03C7"
  note: The existing bundled finite-dimensional representation category supplies the
    vector space and its action, with irreducibility asserted separately.
- markdown: with central character \(\chi\)
  lean: "HasCentralCharacter W.\u03C1 \u03C7; \u2200 (z : Subgroup.center E) (v :\
    \ V), \u03C1 (z : E) v = (\u03C7 z : \u2102) \u2022 v"
  note: The supplied predicate is scalar action on every vector, not merely equality
    of character traces.
- markdown: By Maschke's theorem, this nonzero representation contains an irreducible
    subrepresentation.
  lean: "IsSemisimpleModule.exists_simple_submodule \u2102[E] \u03C1.asModule"
  note: The proof constructs nonzero coinduction and a simple constituent, then transports
    the constituent through a finite basis. The transport does not restrict the universe
    of E or alter the central action.
risks: []
recommendation: Accept the alignment for every finite group and every character of
  its center.
```
