---
agent: alignment-verifier
node_id: unitary_shimura.finite_central_character
repository: langlands
declaration: Langlands.RealCoveringGroups.finite_central_character_spec
classification: aligned
created_at: "2026-10-31T06:53:21+00:00"
---

# Lean Alignment Review: unitary_shimura.finite_central_character

```yaml
agent: alignment-verifier
node_id: unitary_shimura.finite_central_character
repository: langlands
declaration: Langlands.RealCoveringGroups.finite_central_character_spec
classification: aligned
evidence:
- markdown: of finite groups with \(H\) abelian. Put \(Z=Z(\widetilde H)\).
  lean: 'variable {G E : Type*} [CommGroup G] [Group E] [Fintype E]; C : RealCoveringGroup.AlgebraicDoubleCover
    G E'
  note: "E is the covering group and G is the abelian quotient. The supplied cover\
    \ definition has a surjective projection, central kernel {1,C.z}, and C.z \u2260\
    \ 1. Finiteness of E also implies finiteness of G through the surjective projection,\
    \ so no group-finiteness hypothesis is lost."
- markdown: \(\chi(\epsilon)=-1\)
  lean: "(\u03C7 : Subgroup.center E \u2192* \u2102\u02E3) (h\u03C7z : (\u03C7 \u27E8\
    C.z, z_mem_center C\u27E9 : \u2102) = -1)"
  note: The character has precisely the stated central domain and multiplicative scalar
    codomain. The distinguished nonidentity kernel element is regarded as a central
    element without changing it.
- markdown: irreducible complex representations \(\pi_\chi\)
  lean: "\u2203 \u03C0 : FDRep \u2102 E, Representation.IsIrreducible \u03C0.\u03C1\
    \ \u2227 C.IsGenuine \u03C0.\u03C1 \u2227 HasCentralCharacter \u03C0.\u03C1 \u03C7"
  note: The theorem supplies an irreducible representation with the prescribed scalar
    action. The supplied HasCentralCharacter definition states that scalar action
    pointwise, and genuineness is exactly the negative-identity action of C.z.
- markdown: there is exactly one isomorphism class of
  lean: "\u2200 \u03C3 : Rep \u2102 E, Representation.IsIrreducible \u03C3.\u03C1\
    \ \u2192 HasCentralCharacter \u03C3.\u03C1 \u03C7 \u2192 Nonempty (Representation.Equiv\
    \ \u03C0.\u03C1 \u03C3.\u03C1)"
  note: Every irreducible complex representation with the prescribed central character
    is equivalent to the supplied representative. The quantifier is over arbitrary
    representations, not only FDRep. The included finite-dimensionality lemma derives
    finite dimension from irreducibility and finiteness of E before applying the uniqueness
    theorem.
- markdown: d^2=[\widetilde H:Z]
  lean: "Module.finrank \u2102 \u03C0 ^ 2 = (Subgroup.center E).index"
  note: The representative is finite-dimensional, so finrank is its complex dimension,
    and the subgroup index is exactly the displayed index of the center in the covering
    group.
- markdown: \operatorname{Ind}_{Z}^{\widetilde H}(\chi)\simeq\pi_\chi^{\oplus d}.
  lean: "Nonempty (Representation.Equiv (Rep.ind (Subgroup.center E).subtype (Rep.of\
    \ (centralCharacterRepresentation \u03C7))).\u03C1 (Representation.directSum (fun\
    \ _ : Fin (Module.finrank \u2102 \u03C0) \u21A6 \u03C0.\u03C1)))"
  note: "Induction is along the actual inclusion of the center. The supplied scalar\
    \ representation has action a \u21A6 \u03C7(z)a by definitional equality. The\
    \ target is the direct sum of exactly dim \u03C0 copies of \u03C0, and the conclusion\
    \ is an equivalence of representations."
- markdown: This is the finite-group specialization of [ABPTV, Proposition 2.2]
  lean: This theorem concerns finite groups; the broader Lie-group assertion in ABPTV
    requires a separate argument.
  note: The declaration and the node have the same finite-group scope and make no
    assertion about the broader Lie-group case.
risks: []
recommendation: Accept the alignment of the complete finite-group classification statement,
  including unrestricted uniqueness and the induced decomposition.
```
