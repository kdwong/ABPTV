---
agent: alignment-verifier
node_id: unitary_shimura.genuine_central_character_uniqueness
repository: langlands
declaration: Langlands.RealCoveringGroups.genuine_central_character_spec
classification: aligned
created_at: "2026-10-31T06:47:41+00:00"
---

# Lean Alignment Review: unitary_shimura.genuine_central_character_uniqueness

```yaml
agent: alignment-verifier
node_id: unitary_shimura.genuine_central_character_uniqueness
repository: langlands
declaration: Langlands.RealCoveringGroups.genuine_central_character_spec
classification: aligned
evidence:
- markdown: Let \(p:E\twoheadrightarrow G\) be a central double cover of finite groups,
    with \(\ker p=\{1,\epsilon\}\), and suppose that \(G\) is abelian.
  lean: '[CommGroup G] [Group E]; C : RealCoveringGroup.AlgebraicDoubleCover G E;
    [Fintype E]'
  note: The supplied cover definition includes surjectivity, a nonidentity central
    involution, and the stated two-element kernel. Finiteness of G follows from surjectivity
    and finiteness of E; the explicit finite enumeration adds no mathematical hypothesis.
- markdown: irreducible representations on finite-dimensional complex vector spaces
  lean: "[Module \u2102 V] [FiniteDimensional \u2102 V]; [Module \u2102 W] [FiniteDimensional\
    \ \u2102 W]; [Representation.IsIrreducible \u03C1] [Representation.IsIrreducible\
    \ \u03C3]"
  note: Both complex vector spaces, their finite dimensions, and the two irreducibility
    assumptions agree.
- markdown: Suppose that \(\rho\) is genuine, meaning \(\rho(\epsilon)=-\operatorname{id}_V\),
    and that both representations have ... central character ... \(\chi:Z(E)\to\mathbb
    C^\times\).
  lean: "(h\u03C1 : C.IsGenuine \u03C1) (h\u03C1\u03C7 : HasCentralCharacter \u03C1\
    \ \u03C7) (h\u03C3\u03C7 : HasCentralCharacter \u03C3 \u03C7)"
  note: "The bounded definitions identify genuineness with the distinguished involution\
    \ acting by negative identity and central character with pointwise scalar action\
    \ by \u03C7. Genuineness is imposed on \u03C1 exactly as in the statement."
- markdown: 1. There exists an isomorphism of representations \(\rho\simeq\sigma\).
    2. \((\dim_{\mathbb C}V)^2=[E:Z(E)]\).
  lean: "Nonempty (Representation.Equiv \u03C1 \u03C3) \u2227 Module.finrank \u2102\
    \ V ^ 2 = (Subgroup.center E).index"
  note: "The two conjuncts are precisely existence of a representation isomorphism\
    \ and the stated dimension-square identity; existence of \u03C1 or \u03C3 is not\
    \ asserted."
risks: []
recommendation: Accept the alignment while retaining the stated finite-group scope
  and the distinction from the separate existence and induction assertions.
```
