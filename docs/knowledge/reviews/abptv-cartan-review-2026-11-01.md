---
agent: independent-cartan-reviewer
target: unitary_shimura.cartan_involutions
decision: accepted
semantic_audit:
  formal_core: pass
  non_descriptive: pass
  dependency_grounding: pass
  source_reference: pass
  lean_link_vs_alignment: pass
---

# Review of the Cartan-involution constituent

Date: 2026-11-01.

This is an independent source-level review of `CartanInvolution.lean`
and `cartan_involutions.md`. Compiler and axiom verification are separate
evidence supplied by the parent agent.

## Scope and definitions

The Lie-algebra predicate has the precise finite-dimensional real
semisimple hypotheses. Its argument is Mathlib's existing `LieEquiv`,
and its associated form is literally the negative Killing form with the
given automorphism in its second argument. Positive definiteness is
Mathlib's existing `QuadraticMap.PosDef` on the diagonal quadratic map.
This agrees with the written inequality for every nonzero vector.

The group predicate retains an actual smooth real Lie group and the
actual `GroupLieAlgebra I G`. It takes an existing `MulAut G`, requires
its actual smoothness and involutivity, and applies `mfderiv I I θ 1`
to the actual tangent space at the identity. No independently supplied
Lie algebra, differential, or group-Lie-algebra correspondence is substituted.
The complete finite-dimensional normed real model in the Lean assumptions
does not narrow the written finite-dimensional real setting.

## The two lemmas

`cartanForm_isSymm` uses invariance and symmetry of the existing Killing
form, followed by the actual involutivity equation. The Lean assertion is
more general than the written finite-dimensional semisimple context;
this does not weaken the stated lemma.

`mfderiv_one_involutive` differentiates the actual equation
`θ ∘ θ = id`. The group-automorphism law fixes the identity, so the
manifold chain rule gives the square of the actual derivative as the
identity on the tangent space. The Lean proof follows this argument
literally and uses no separately postulated derivative properties.

## Semantic gates

- **Formal core:** pass. Both predicates and both lemmas state precise
  mathematical conditions with explicit assumptions.
- **Non-descriptive:** pass. The definitions use the existing Killing form,
  Lie automorphism, tangent Lie algebra, manifold differential, and
  positive-definiteness predicate. There is no unnamed replacement object.
- **Dependency grounding:** pass. The imported Mathlib declarations supply
  the relevant definitions and the two comparison identities used in the
  proofs; no unproved ABPTV-specific assertion is a hidden premise.
- **Source reference:** pass. The registered ABPTV reference identifies the
  Cartan-involution convention in the group setup. The node gives the
  standard semisimple Killing-form definition explicitly and does not
  claim that the cited page proves an existence or compactness theorem.
- **Lean link versus alignment:** pass for the five-declaration family.
  The definitions and lemma conclusions agree with the written entry.

## Boundaries of acceptance

The acceptance does not certify bracket preservation by the derivative
of an arbitrary smooth group homomorphism. The module and node explicitly
retain that result as a separate comparison theorem and do not identify
the group and Lie-algebra Cartan predicates without it. Existence of a
Cartan involution, maximal compactness of the fixed subgroup, and the
analytic Lie structure on the real points of an algebraic group are not
proved here. The Killing-form definition is not extended to a reductive
Lie algebra with nonzero center.

No revision is required for the stated scope.
