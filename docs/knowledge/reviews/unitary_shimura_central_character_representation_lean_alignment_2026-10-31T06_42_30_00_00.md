---
agent: alignment-verifier
node_id: unitary_shimura.central_character_representation
repository: langlands
declaration: Langlands.RealCoveringGroups.centralCharacterRepresentation
classification: aligned
created_at: "2026-10-31T06:42:30+00:00"
---

# Lean Alignment Review: unitary_shimura.central_character_representation

```yaml
agent: alignment-verifier
node_id: unitary_shimura.central_character_representation
repository: langlands
declaration: Langlands.RealCoveringGroups.centralCharacterRepresentation
classification: aligned
evidence:
- markdown: is the representation of \(Z(E)\) on \(\mathbb C\)
  lean: "Representation \u2102 (Subgroup.center E) \u2102"
  note: The representation acts on the one-dimensional complex vector space C and
    has precisely the stated acting group.
- markdown: z\cdot a=\chi(z)a
  lean: "centralCharacterRepresentation \u03C7 z a = (\u03C7 z : \u2102) * a := rfl"
  note: The supplied evaluation theorem is a definitional equality, so the action
    is exactly multiplication by the prescribed scalar.
- markdown: The homomorphism property of \(\chi\) proves the representation identities.
  lean: "(algebraMap \u2102 (Module.End \u2102 \u2102)).toMonoidHom.comp ((Units.coeHom\
    \ \u2102).comp \u03C7)"
  note: The displayed composite sends each central element to its scalar endomorphism.
    The homomorphisms preserve the identity and multiplication, as required.
risks: []
recommendation: Accept the alignment; the declared scalar-action definition is faithful
  to the mathematical definition.
```
