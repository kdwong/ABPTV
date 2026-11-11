---
agent: alignment-verifier
node_id: unitary_shimura.notation
repository: langlands
declaration: Langlands.RealCoveringGroups.IsSubgroupLieAlgebra
classification: aligned
created_at: "2026-11-01T02:36:36+00:00"
---

# Lean Alignment Review: unitary_shimura.notation

```yaml
agent: alignment-verifier
node_id: unitary_shimura.notation
repository: langlands
declaration: Langlands.RealCoveringGroups.IsSubgroupLieAlgebra
classification: aligned
evidence:
- markdown: The given real algebraic group satisfies the three algebraic conditions
    on its original scheme.
  lean: Langlands.RealCoveringGroups.IsSplitSimplyConnectedAlmostSimpleRealGroup
  note: The previously formalized defining dependency retains the actual complexification,
    central-isogeny condition and split geometrically maximal torus.
- markdown: K is fixed, A is B intersect theta(B), M is A intersect K, and A0 is the
    identity component of A.
  lean: cartanFixedSubgroup; borelThetaIntersection; compactCartanIntersection; cartanIdentityComponent
    and their eight comparisons
  note: The equalizer, images, intersections and component are the existing subgroup
    constructions; M equals B intersect K is proved.
- markdown: N is the real-point image of the actual unipotent radical inside the actual
    Borel.
  lean: IsUnipotentRadical; unipotentRadicalRealPoints; mem_unipotentRadicalRealPoints;
    unipotentRadicalRealPoints_le
  note: The radical is greatest among the stated subgroup schemes inside B; the point
    map is the composite of the original inclusions.
- markdown: The subgroup Lie algebras are the actual inclusion differential ranges,
    with explicit smoothness and injectivity.
  lean: IsSubgroupLieAlgebra; subgroupLieAlgebraEquiv; subgroupParameterEquiv and
    their evaluation comparisons
  note: Only supplied compatible Lie structures on the original carriers are used.
    The identifications are linear equivalences induced by the actual derivatives.
- markdown: The Borel roots are the canonical Lie roots whose root spaces lie in the
    actual Borel Lie subalgebra.
  lean: rootsInLieSubalgebra; IsBorelPositiveSystem
  note: A base of the existing canonical root system is required to have precisely
    that positive subset. Existence of a compatible base is not asserted.
- markdown: Complex parameters are actual real-linear maps from Lie(A) to the complex
    field, with the inverse-pullback Weyl action.
  lean: complexParameterRepresentation; subgroupComplexParameterRepresentation and
    their evaluation and reflection formulas
  note: The existing contravariant coweight maps and actual inclusion differential
    determine the action; no unrelated Weyl action is supplied.
- markdown: The central double cover, its distinguished element, subgroup preimages
    and genuineness are unchanged; the principal cover is connected.
  lean: IsConnectedLieGroupDoubleCover; existing IsLieGroupDoubleCover, preimageCover
    and Ma AlgebraicDoubleCover.IsGenuine
  note: Connectedness concerns the original total group. Smoothness and the covering
    condition concern the original projection.
- markdown: Harish-Chandra modules, invariant Hermitian forms, nondegeneracy and unitarizability
    retain all the stated conditions.
  lean: Existing IsHarishChandraModule; IsHermitianHarishChandraModule; IsUnitarizableHarishChandraModule;
    isUnitarizableHarishChandraModule_iff
  note: The actual compact map is the cover projection composed with the subgroup
    inclusion; the complexification order is the existing complex tensor real Lie
    algebra.
- markdown: Compact types are isomorphism classes of smooth irreducible finite-dimensional
    complex representations.
  lean: CompactType; compactTypeMk; compactTypeMk_eq_iff
  note: The quotient is Mathlib's isomorphism setoid on a full subcategory of the
    existing FDRep category.
risks:
- Acceptance is limited to the revised conditional definition. The three separate
  staged theorem goals retain real-point Lie existence, algebraic/tangent and Borel/Cartan
  comparisons, and connected-cover existence and uniqueness.
recommendation: Accept the stated conditional definitions and companion comparisons
  only; leave the explicit existence and comparison theorem goals staged.
```
