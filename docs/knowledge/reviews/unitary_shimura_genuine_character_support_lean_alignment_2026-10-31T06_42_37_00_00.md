---
agent: alignment-verifier
node_id: unitary_shimura.genuine_character_support
repository: langlands
declaration: Langlands.RealCoveringGroups.character_eq_zero_of_not_mem_center
classification: aligned
created_at: "2026-10-31T06:42:37+00:00"
---

# Lean Alignment Review: unitary_shimura.genuine_character_support

```yaml
agent: alignment-verifier
node_id: unitary_shimura.genuine_character_support
repository: langlands
declaration: Langlands.RealCoveringGroups.character_eq_zero_of_not_mem_center
classification: aligned
evidence:
- markdown: Let \(p:E\twoheadrightarrow G\) be a central double cover
  lean: '[CommGroup G] [Group E]; C : RealCoveringGroup.AlgebraicDoubleCover G E'
  note: "The supplied cover definition includes surjectivity, centrality of C.z, C.z\
    \ \u2260 1, and kernel_iff. These are the stated central double-cover hypotheses."
- markdown: \(\rho(\epsilon)=-\operatorname{id}_V\)
  lean: "[AddCommGroup V] [Module \u2102 V] [FiniteDimensional \u2102 V]; h\u03C1\
    \ : C.IsGenuine \u03C1"
  note: "The supplied genuine predicate is \u2200 v, \u03C1 C.z v = -v, which is exactly\
    \ the negative-identity condition."
- markdown: Then \(\theta_\rho(g)=0\) for every \(g\notin Z(E)\).
  lean: "{g : E} (hg : g \u2209 Subgroup.center E) : \u03C1.character g = 0"
  note: The quantified element, exclusion of the center, and vanishing conclusion
    agree.
- markdown: Neither finiteness of \(E\) nor irreducibility of \(\rho\) is required.
  lean: "variable {G E V : Type*} [CommGroup G] [Group E]; theorem character_eq_zero_of_not_mem_center\
    \ (\u03C1 : Representation \u2102 E V) [FiniteDimensional \u2102 V]"
  note: The complete supplied variable context and signature contain neither hypothesis.
- markdown: \theta_\rho(\epsilon g)=-\theta_\rho(g).
  lean: "exists_conjugate_eq_z_mul C hg; have hc := \u03C1.char_conj g h; rw [hh,\
    \ hneg] at hc"
  note: The proof follows the same conjugacy argument, and the final complex linear
    combination derives zero from the negative equality.
risks: []
recommendation: Accept the alignment for the algebraic character-support lemma as
  stated.
```
