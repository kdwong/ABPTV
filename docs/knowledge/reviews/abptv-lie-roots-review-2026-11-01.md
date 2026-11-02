---
agent: independent-lie-roots-reviewer
target: root_data.lie_root_system
decision: accepted
semantic_audit:
  formal_core: pass
  non_descriptive: pass
  dependency_grounding: pass
  source_reference: waived
  lean_link_vs_alignment: pass
---

# Review of Lie roots and Weyl evaluation

Date: 2026-11-01.

This is an independent source-level review of `LieRootSystem.lean` and the
written entry `root_data.lie_root_system`. Compiler and axiom checks are
separate requirements and are not certified by this report.

## Actual Lie algebra and scope

The Lean variables are a field of characteristic zero, a finite-dimensional
Lie algebra with `LieAlgebra.IsKilling`, and the specified Cartan subalgebra
with `IsTriangularizable` for its adjoint action. Mathlib defines `IsKilling`
by the vanishing of the Killing orthogonal complement of the whole Lie
algebra; this is precisely nonsingularity in the stated finite-dimensional
field setting. The splitting hypothesis is therefore retained explicitly.

All roots, coroots, root spaces, and Weyl elements belong to Mathlib's
`IsKilling.rootSystem H` on this particular Cartan subalgebra. No unrelated
root datum or independently chosen Weyl action is substituted. The theorem
about a function `χ : H → K` agrees with the written quantification over
all such functions, including the zero function. The forward implication
uses Mathlib's genuine-eigenvector theorem for generalized root spaces;
the reverse implication uses the existing weight-space inclusion.

## Pairing, integrality, and action orientation

The pairing has the declared order: `pairing β α` is evaluation of the
root `β` on the coroot of `α`. The integer assertion uses the canonical
crystallographic pairing of that same root system. The reflection formula
evaluates the existing reflection on an arbitrary Cartan functional, with
the coefficient and root in the stated positions.

The contravariant Cartan map is the actual
`RootPairing.Equiv.coweightEquiv`. Mathlib's `coweightEquiv_comp_toLin`
states the reverse composition law, hence
`c_(uv) = c_v ∘ c_u`. The conventional left action on the Cartan is
therefore `c_w⁻¹`. The proof uses the existing transpose identity to obtain
exactly `(w • φ)(h) = φ(c_w(h))`, which agrees with
`φ(w⁻¹ h)` under that declared convention. It would be incorrect to
insert a further inverse in the Lean formula.

`lieRoot_weyl_root_evaluation` uses the actual canonical permutation of
the roots, not a new action on their indices. Substituting this equality
into the root-space characterization proves the final eigenvalue formula.
There is no assertion here that the Weyl element itself has been lifted
to a group automorphism carrying one root space to another.

## Semantic gates

- **Formal core:** pass. The statement gives the precise field, finite
  dimension, nonsingular Killing form, Cartan, and splitting assumptions.
- **Non-descriptive:** pass. Every construction is an existing Mathlib
  construction on the actual supplied Lie algebra and Cartan subalgebra.
- **Dependency grounding:** pass. The declared root-system and Weyl-group
  entries and the imported Lie-root construction supply the stated objects.
  The proofs use root-space comparison, crystallographic integrality,
  reflection, and transpose identities from those constructions.
- **Source reference:** waived. This is a foundational consequence of the
  pinned Mathlib Lie-root and Weyl-group declarations; the project permits
  source-free foundational entries. No unverified paper-specific source
  location or group-scheme comparison is asserted.
- **Lean link versus alignment:** pass for the seven-declaration family,
  subject to separate successful compilation and axiom checks.

## Boundaries

These are Lie-theoretic statements over the ground field `K`. They do not
identify the Cartan subalgebra with the Lie algebra of a particular
algebraic torus, identify Lie roots with algebraic characters, choose a
positive system, or construct the relevant real-group Weyl representatives.
Such comparisons remain separate. Within this scope, no revision of the
mathematical statement or the action convention is required.
