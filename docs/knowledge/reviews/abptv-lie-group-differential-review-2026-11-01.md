---
agent: independent-lie-group-differential-reviewer
target:
  node_id: unitary_shimura.lie_group_differential
  path: docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/lie_group_differential.md
decision: accepted
created_at: "2026-11-01"
inputs:
  - lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/LieGroupDifferential.lean
  - docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/lie_group_differential.md
  - docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/00_prerequisites/01_lie_groups/cartan_involutions.md
semantic_audit:
  formal_core: pass
  non_descriptive: pass
  dependency_grounding: pass
  source_reference: waived
  lean_link_vs_alignment: pass
generality:
  reviewed: true
  prompt: "Is the existing tangent Lie bracket preserved by the actual derivative, and does the Cartan comparison retain the necessary group involutivity?"
  verdict: "Yes. Smoothness of the actual automorphism and its inverse is explicit. The main result permits a complete normed real model space; finite dimension and semisimplicity enter only the Cartan comparison. Group involutivity is retained even for disconnected groups."
---

# Review of the actual Lie-group differential

This is an independent statement and proof review of the four principal
declarations in `LieGroupDifferential.lean` and their written entry. The
mdblueprint node-review rubric was applied. The displayed bracket assertion
was additionally compared with its Python-generated bounded alignment
description. Compilation, axiom checks, final links, and admission remain
separate obligations. This report does not admit the entry.

## Existing tangent space and bracket

The domain is precisely Mathlib's `GroupLieAlgebra I G`, the tangent space
at the identity of the supplied real Lie group. Its bracket is the existing
bracket obtained by evaluating the bracket of the associated left-invariant
vector fields at the identity. The proof uses Mathlib's existing
`mulInvariantVectorField` and `VectorField.mpullback_mlieBracket`.

The map under consideration is exactly `mfderiv I I θ (1 : G)` for the
given `θ : MulAut G`. The codomain is regarded as the tangent space at the
identity because `θ 1 = 1`. The explicit bracket type in
`mfderiv_mulAut_map_lie` selects the same existing tangent-at-identity
bracket on the right-hand side. It does not choose an unrelated bracket on
the normed model space.

No independent differential, Lie algebra, vector-field carrier, or
algebraic-real-points identification is a hypothesis or definition.

## Proof of bracket preservation

The private inverse-composition calculation applies the actual manifold
chain rule to the two inverse maps. It proves that their derivatives are
mutually inverse at the appropriate points. The resulting continuous linear
equivalence has the actual derivative as its forward map and the derivative
of `θ.symm` as its inverse.

The invariant-field calculation differentiates the literal homomorphism
identity `θ ∘ L_g = L_(θ g) ∘ θ` at the identity. This yields the equality
between the derivative image of the field associated to a tangent vector
and the field associated to its derivative image. Thus the pullback by `θ`
of the latter invariant field is the original invariant field.

This last step uses the proved inverse derivative. This is significant:
Mathlib defines a general vector-field pullback by the inverse derivative,
with value zero when that derivative is not invertible. The present proof
does not infer a nontrivial identity from that convention. Invertibility
has already been established using the actual smooth inverse.

The existing pullback theorem for vector-field brackets is then applied to
the two invariant fields and evaluated at the identity. Their pullbacks
have just been identified with the original invariant fields. The resulting
equality is the inverse derivative applied to the bracket of the two image
vectors equals their original bracket. Applying the derivative and using
the other inverse-composition identity gives precisely bracket
preservation. The order of the two bracket arguments is unchanged.

All regularity hypotheses used in these steps are present. The group is
smooth; its invariant fields have the differentiability required by
Mathlib's theorem; and both maps of the automorphism are smooth. The
complete normed model space is explicit, as required by the existing
tangent Lie-algebra construction.

## Lie equivalence and Cartan comparison

`mulAutDifferential` consists of the just-constructed continuous linear
equivalence, regarded as a linear equivalence, together with the proved
bracket-preservation property. Its evaluation comparison
`mulAutDifferential_apply` is `rfl`. Consequently this is the actual
derivative as an existing `LieEquiv`, rather than an independently chosen
Lie automorphism satisfying a proposed comparison.

In `isGroupCartanInvolution_iff`, finite dimension and semisimplicity are
retained. On the forward implication, actual group involutivity implies
involutivity of the derivative by the already proved chain-rule result.
The positive twisted Killing quadratic form is exactly the same form in
the group and Lie-algebra predicates. On the reverse implication, the
given group involutivity and the given smoothness of `θ` are retained,
and positivity is extracted from the Lie-algebra Cartan condition.

The comparison does not infer involutivity of a group automorphism from
involutivity of its derivative. This distinction is necessary for
disconnected groups and is preserved explicitly in both the statement and
proof. No existence or compactness theorem for Cartan involutions follows
from this comparison alone.

## Scope and semantic gates

Bracket preservation is more generally valid for smooth Lie-group
homomorphisms. The present entry deliberately treats automorphisms with
smooth inverse because its conclusion constructs a Lie algebra
automorphism and compares Cartan involutions. This is a coherent useful
scope, rather than an omitted hypothesis. The first three declarations do
not impose finite dimension or semisimplicity; those assumptions appear
only in the Cartan comparison.

- **Formal core:** pass. The derivative automorphism, its bracket equation,
  and the finite-dimensional semisimple Cartan equivalence are explicitly
  stated.
- **Non-descriptive:** pass. The entry is principally a theorem and its
  proof, using the actual existing objects.
- **Dependency grounding:** pass. The existing Cartan predicates and
  derivative involutivity are the named dependency. The tangent bracket,
  invariant fields, chain rule, and bracket pullback theorem are the
  existing Mathlib constructions used in the proof.
- **Source reference:** waived. The project explicitly sets
  `sources.require_source_spans: false`. The actual Mathlib definitions and
  proof dependencies were inspected, rather than replacing a proof by an
  unsupported external assertion.
- **Lean link versus alignment:** pass for all four independently examined
  declarations. The bounded bracket comparison matches the displayed
  equation exactly; the full source review additionally checks the Lie
  equivalence and Cartan comparison. Mere declaration links or Blueprint
  markers are not treated as mathematical evidence.

No mathematical revision is required. The manifold realization of real
points of an algebraic group, comparison with algebraic tangent spaces,
and global structure theorems for real reductive groups remain distinct
assertions and are not claimed here.
