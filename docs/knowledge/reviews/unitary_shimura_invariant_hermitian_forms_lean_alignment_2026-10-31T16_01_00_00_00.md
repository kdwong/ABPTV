---
agent: alignment-verifier
node_id: unitary_shimura.invariant_hermitian_forms
repository: langlands
declaration: Langlands.RealCoveringGroups.IsUnitarizable
classification: aligned
created_at: "2026-10-31T16:01:00+00:00"
---

# Lean Alignment Review: unitary_shimura.invariant_hermitian_forms

```yaml
agent: alignment-verifier
node_id: unitary_shimura.invariant_hermitian_forms
repository: langlands
declaration: Langlands.RealCoveringGroups.IsUnitarizable
classification: aligned
evidence:
- markdown: A complex group representation and a real Lie algebra acting by complex-linear
    endomorphisms are specified on a complex vector space.
  lean: "\u03C1 : Representation \u2102 K V; \u03C3 : L \u2192\u2097\u2045\u211D\u2046\
    \ Module.End \u2102 V; [Module \u211D V] [IsScalarTower \u211D \u2102 V]."
  note: The real scalar hypotheses express the compatible restriction of complex scalars,
    not an additional geometric hypothesis. The infinitesimal generators remain real.
- markdown: An invariant Hermitian form is conjugate linear in the first variable,
    Hermitian, and satisfies the two displayed invariance equations.
  lean: "The companion IsInvariantHermitianForm uses h : V \u2192\u2097\u22C6[\u2102\
    ] V \u2192\u2097[\u2102] \u2102, h.IsSymm, group invariance, and infinitesimal\
    \ skew invariance literally."
  note: No alternative form or representation structure is introduced. h.flip is confined
    to the stated adjoint comparisons.
- markdown: Unitarizability means existence of an invariant positive definite Hermitian
    form, with strictly positive real diagonal away from zero.
  lean: "IsUnitarizable quantifies over InnerProductSpace.Core \u2102 V with the two\
    \ invariance equations; isUnitarizable_iff proves equivalence with \u2203 h, IsInvariantHermitianForm\
    \ \u03C1 \u03C3 h \u2227 \u2200 v \u2260 0, 0 < (h v v).re."
  note: Inspection of Core confirms it contains scalar-product axioms without a norm,
    topology, finite-dimensionality, or completeness requirement. The equivalence
    proves both directions, including real diagonal and definiteness.
- markdown: The group and infinitesimal adjoint equations are equivalent to invariance.
  lean: group_invariant_iff_isAdjointPair, infinitesimal_invariant_iff_isAdjointPair,
    and isInvariantHermitianForm_iff compare h.flip with the existing IsAdjointPair
    predicate.
  note: Expanding IsAdjointPair and interchanging dummy variables gives precisely
    the written equations, with inverse group action and negative infinitesimal action.
risks:
- This source-level alignment review does not certify compilation or axioms; the parent
  agent must provide that evidence.
- These are definitions for specified actions, not a construction of a Harish-Chandra
  module or a unitary globalization theorem.
recommendation: Accept source alignment of IsUnitarizable together with the companion
  definition and four comparison theorems; retain the distinction from the incomplete
  full notation entry.
```
