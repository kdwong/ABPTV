---
agent: alignment-verifier
node_id: unitary_shimura.harish_chandra_modules
repository: langlands
declaration: Langlands.RealCoveringGroups.IsHarishChandraModule
classification: aligned
created_at: "2026-10-31T17:18:06+00:00"
---

# Lean Alignment Review: unitary_shimura.harish_chandra_modules

```yaml
agent: alignment-verifier
node_id: unitary_shimura.harish_chandra_modules
repository: langlands
declaration: Langlands.RealCoveringGroups.IsHarishChandraModule
classification: aligned
evidence:
- markdown: The actual finite-dimensional real Lie groups have a smooth compact map
    with finite kernel.
  lean: "IsHarishChandraModule retains CompactSpace K, T2Space for G and K, finite-dimensional\
    \ real models, LieGroup structures, ContMDiff IK IG \u221E i, and Finite i.ker."
  note: Finite kernel includes the ABPTV compact covering group mapping to the linear
    base group, rather than incorrectly demanding an injective covering projection.
- markdown: The complex Lie algebra is the complexification of the actual ambient
    tangent Lie algebra. The compact action is smooth locally finite and admissible.
  lean: "\u03C3 : (\u2102 \u2297[\u211D] GroupLieAlgebra IG G) \u2192\u2097\u2045\u2102\
    \u2046 Module.End \u2102 V; the predicate includes IsSmoothLocallyFinite and IsAdmissible."
  note: No detached abstract Lie algebra, representation, or multiplicity space replaces
    the specified objects.
- markdown: On every smooth finite invariant subspace, the actual orbit derivative
    agrees with the action through the actual compact differential.
  lean: "The universal S,hS,smoothness,v,X clause states S.toSubmodule.subtype (finiteOrbitDerivative\
    \ ... v X) = \u03C3 (1 \u2297\u209C[\u211D] (mfderiv IK IG i 1 X)) (v : V)."
  note: Smooth local finiteness guarantees such a subspace for every vector, so the
    differential condition is nonvacuous. Norm independence of the actual derivative
    is separately proved.
- markdown: Covariance holds for every compact element, every vector, and every element
    of the full complexified Lie algebra.
  lean: "The covariance clause quantifies k : K, X : \u2102 \u2297[\u211D] GroupLieAlgebra\
    \ IG G, and v : V, and uses TensorProduct.map id of the actual mfderiv of conjugation\
    \ by i k."
  note: This is the actual adjoint derivative with its standard complexification;
    it is not restricted to a basis or to the compact Lie algebra.
- markdown: Finite generation is over the ordinary universal enveloping algebra with
    the action extending the specified Lie action.
  lean: "IsFinitelyGeneratedLieAction uses UniversalEnvelopingAlgebra.lift \u2102\
    \ \u03C3, Module.compHom V of its ring homomorphism, and Module.Finite for that\
    \ action. envelopingAction_\u03B9_apply verifies the generator action."
  note: The coefficient ring and scalar action are exactly those in the written definition;
    the original vector space is retained.
- markdown: "The underlying real Lie action is \u03C3_R(X) = \u03C3(1 tensor X), permitting\
    \ the existing invariant-Hermitian and unitarizability definitions."
  lean: "realLieAction composes \u03C3 restricted to real scalars with TensorProduct.mk\
    \ \u211D \u2102 g\u2080 1; bracket preservation uses the existing tensor bracket\
    \ formula. realLieAction_apply gives the literal evaluation identity."
  note: The result has exactly the real Lie-homomorphism type required by the existing
    Hermitian predicates. It neither requires skew-adjointness for every complex generator
    nor asserts existence of a positive form.
risks:
- This source review does not certify final elaboration, compilation, or axioms; the
  parent agent provides that evidence separately.
- The definition concerns supplied Lie groups and actions. Real-point manifold realization,
  the specific ABPTV group constructions, differential-functoriality comparisons,
  and unitary globalization remain separate results.
recommendation: Accept source alignment of the complete finite-kernel Harish-Chandra
  predicate and its seven linked declarations, including the underlying-real-action
  bridge.
```
