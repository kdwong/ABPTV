---
agent: alignment-verifier
node_id: unitary_shimura.cartan_involutions
repository: langlands
declaration: Langlands.RealCoveringGroups.IsGroupCartanInvolution
classification: aligned
created_at: "2026-10-31T17:17:55+00:00"
---

# Lean Alignment Review: unitary_shimura.cartan_involutions

```yaml
agent: alignment-verifier
node_id: unitary_shimura.cartan_involutions
repository: langlands
declaration: Langlands.RealCoveringGroups.IsGroupCartanInvolution
classification: aligned
evidence:
- markdown: A finite-dimensional real semisimple Lie algebra has a Cartan involution
    precisely when its Lie automorphism is involutive and the twisted negative Killing
    form is positive definite.
  lean: "IsCartanInvolution [FiniteDimensional \u211D L] [LieAlgebra.IsSemisimple\
    \ \u211D L] (\u03D1 : L \u2243\u2097\u2045\u211D\u2046 L) := Function.Involutive\
    \ \u03D1 \u2227 (cartanForm \u03D1).toQuadraticMap.PosDef."
  note: "cartanForm is literally -(killingForm \u211D L).compl\u2082 \u03D1.toLinearMap;\
    \ the existing diagonal quadratic predicate gives the written nonzero-vector inequality."
- markdown: The group condition uses the actual tangent Lie algebra and the differential
    of the given smooth group automorphism at the identity.
  lean: "IsGroupCartanInvolution uses GroupLieAlgebra I G, \u03B8 : MulAut G, ContMDiff\
    \ I I \u221E \u03B8, Function.Involutive \u03B8, and mfderiv I I \u03B8 (1 : G)."
  note: The finite-dimensional real semisimple hypotheses are retained. No independently
    supplied differential or Lie algebra is used.
- markdown: The twisted Killing form is symmetric for an involutive Lie algebra automorphism,
    and the derivative of an involutive smooth group automorphism is involutive.
  lean: "cartanForm_isSymm uses killingForm_of_equiv_apply and traceForm_comm; mfderiv_one_involutive\
    \ uses the actual mfderiv_comp chain rule and \u03B8(1)=1."
  note: These companion declarations establish the two written lemmas. Their slightly
    more general assumptions do not weaken either result.
risks:
- This source-level review relies on separate compiler and axiom verification from
  the parent agent.
- Derivative bracket preservation and equivalence of the group and Lie-algebra predicates
  are explicitly not claimed.
- Existence, maximal compactness, and the real-points Lie-group construction remain
  separate assertions.
recommendation: Accept alignment of the five-declaration family within the written
  finite-dimensional real semisimple scope, subject to the separately recorded compiler
  and axiom checks.
```
