---
agent: alignment-verifier
node_id: unitary_shimura.induced_central_character
repository: langlands
declaration: Langlands.RealCoveringGroups.nonempty_equiv_ind_central_character
classification: aligned
created_at: "2026-10-31T06:47:50+00:00"
---

# Lean Alignment Review: unitary_shimura.induced_central_character

```yaml
agent: alignment-verifier
node_id: unitary_shimura.induced_central_character
repository: langlands
declaration: Langlands.RealCoveringGroups.nonempty_equiv_ind_central_character
classification: aligned
evidence:
- markdown: Let \(p:E\twoheadrightarrow G\) be a central double cover of finite groups
    ... and suppose that \(G\) is abelian.
  lean: '[CommGroup G] [Group E] [Fintype E]; C : RealCoveringGroup.AlgebraicDoubleCover
    G E'
  note: Ma's supplied definition gives the exact central extension by the distinguished
    involution. Finiteness of the quotient G follows from the stated surjection from
    finite E.
- markdown: Let \(\rho:E\to\operatorname{GL}(V)\) be a genuine irreducible representation
    on a finite-dimensional complex vector space, with central character \(\chi:Z(E)\to\mathbb
    C^\times\).
  lean: "[Module \u2102 V] [FiniteDimensional \u2102 V]; (\u03C1 : Representation\
    \ \u2102 E V); [Representation.IsIrreducible \u03C1]; (h\u03C1 : C.IsGenuine \u03C1\
    ) (h\u03C7 : HasCentralCharacter \u03C1 \u03C7)"
  note: The representation, finite dimension, irreducibility, genuine action, and
    scalar central action all agree with the hypotheses in the Markdown statement.
- markdown: Here \(\chi\) denotes its associated one-dimensional representation, and
    induction means algebraic induction for finite groups.
  lean: "(Rep.ind (Subgroup.center E).subtype (Rep.of (centralCharacterRepresentation\
    \ \u03C7))).\u03C1"
  note: "The source is Mathlib induction along the actual inclusion of the center,\
    \ applied to the supplied one-dimensional representation on \u2102 with action\
    \ a \u21A6 \u03C7(z) * a."
- markdown: \(d=\dim_{\mathbb C}V\). Then \[\operatorname{Ind}_{Z(E)}^E\chi\simeq\rho^{\oplus
    d}.\]
  lean: "Nonempty (Representation.Equiv ... (Representation.directSum (fun _ : Fin\
    \ (Module.finrank \u2102 V) \u21A6 \u03C1)))"
  note: "The target has precisely dim(V) summands, each equal to \u03C1, and the conclusion\
    \ asserts an isomorphism of representations."
risks: []
recommendation: Accept the semantic alignment and record successful Lean compilation
  separately before marking the proof complete.
```
