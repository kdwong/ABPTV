---
agent: independent-cover-hermitian-definitions-reviewer
targets:
  - unitary_shimura.central_double_cover_definition
  - unitary_shimura.hermitian_harish_chandra_modules
decision: accepted
created_at: "2026-11-01"
semantic_audit:
  formal_core: pass
  non_descriptive: pass
  dependency_grounding: pass
  source_reference: waived
  lean_link_vs_alignment: pass
  notes: "The central-cover source gate passes. The Hermitian source gate is waived by sources.require_source_spans: false."
generality:
  reviewed: true
  prompt: "Do the predicates retain the actual cover, actions, differential, and full Harish-Chandra hypotheses, without asserting the missing analytic realization?"
  verdict: "Yes. These are literal predicates on the existing objects. The general central-cover constituent does not select ABPTV's connected nontrivial cover, and no Lie-group realization of algebraic real points or unitary globalization is asserted."
---

# Review of central covers and Hermitian Harish-Chandra modules

This is an independent statement, definition, and elementary-proof review of
`CentralDoubleCover.lean`, `HermitianHarishChandraModules.lean`, and the two
staged entries above. The mdblueprint node-review rubric was applied. The
principal definition comparisons were also checked against Python-generated
bounded alignment descriptions. Compilation, axiom checks, final declaration
metadata, and admission remain separate obligations. This report does not
admit either entry.

## Central double covers

`IsTopologicalDoubleCover C` is precisely
`IsCoveringMap (C.proj : E → G)` on the supplied topological groups. The
argument `C` is Ma's existing `AlgebraicDoubleCover G E`. Its surjectivity,
centrality, distinguished element different from the identity, order-two
relation, and exact two-element kernel are retained as fields of that very
object. In particular, the covering-map condition is not substituted for
algebraic exactness.

`IsLieGroupDoubleCover C` is the conjunction of that topological condition
and `ContMDiff IE IG ∞ C.proj`, on the given finite-dimensional real Lie
groups. The topological-group instances obtained from the supplied Lie-group
structures have the same given group operations and topology. No unrelated
smooth structure or differential is supplied by this definition.

This is a sufficient literal definition of the smooth-cover constituent
stated in the entry. An additional local-diffeomorphism predicate is not
needed to express that sentence. No theorem asserting a differential
isomorphism, a local smooth inverse, or equality of dimensions is claimed in
this constituent. Such conclusions require their own proofs before use.

`preimageCover C H` is a value of Ma's original structure on the existing
groups `H` and `C.preimage H`. Its projection is the existing
`C.proj.subgroupComap H`. Its distinguished element is the original `C.z`
with its membership proof in the inverse-image subgroup. The construction
does not introduce a second cover type or independently choose a kernel
generator.

The two projection and distinguished-element comparisons are definitional
equalities. The new `preimageCover_isGenuine_iff` is likewise exactly
`Iff.rfl` after unfolding Ma's existing `IsGenuine`: the same original
distinguished element acts as negative identity on every vector. This
comparison agrees with the added sentence in the written entry.

The restricted algebraic cover uses the proved surjectivity and exact-kernel
results. Its centrality and order-two equation are the original equations
under the subgroup injection. The topological restriction theorem uses the
proved covering-map restriction to an inverse-image subgroup. It applies to
every subgroup, with its inherited topology. It makes no smooth-subgroup
claim for an arbitrary subgroup.

ABPTV, [Definition 1.1, p. 702](https://doi.org/10.1090/S0894-0347-06-00530-3),
fixes the connected nontrivial double cover of the particular split real
group, denotes subgroup inverse images by the corresponding covered symbol,
and defines genuine representations by the action of the nonidentity kernel
element. These conventions were checked in the local paper. The present
entry intentionally gives the general cover constituent. Existence,
uniqueness, connectedness, nontriviality, and nonlinearity of the particular
ABPTV cover are not consequences of its predicates.

## Hermitian Harish-Chandra modules

`IsHermitianHarishChandraModule i ρ σ h` is literally the conjunction of
the full existing `IsHarishChandraModule i ρ σ`, the existing invariant
Hermitian-form condition for `ρ` and `realLieAction σ`, and Mathlib's
`h.Nondegenerate`. The specified conjugate-first form remains an element of
`V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ`; no new form or representation carrier occurs.

The Harish-Chandra conjunct retains smooth local finiteness, admissibility,
the actual compact differential on finite invariant subspaces, covariance
under the derivative of actual group conjugation, and finite generation
over the existing universal enveloping algebra. The homomorphism
`i : K →* G` retains its smoothness and finite-kernel conditions; it is not
silently required to be injective. Thus compact covering groups remain in
scope.

The real Lie algebra is the actual `GroupLieAlgebra IG G`. Its
complexification is the existing scalar extension
`ℂ ⊗[ℝ] GroupLieAlgebra IG G`. The real action is exactly
`X ↦ σ (1 ⊗ₜ[ℝ] X)`, with the existing scalar restriction. It is not an
independently supplied infinitesimal action. Invariance retains Hermitian
symmetry, compact-group invariance, and the infinitesimal skew-adjointness
equation for that actual real action.

Mathlib's `Nondegenerate` is separation in both arguments, exactly as stated
in the entry. The three projection theorems extract the Harish-Chandra,
invariance, and nondegeneracy conjuncts without weakening them.

`IsUnitarizableHarishChandraModule i ρ σ` is literally the full
Harish-Chandra predicate together with the existing `IsUnitarizable` for
the same compact and real Lie actions. Its characterization uses the
already proved positive-definite-form characterization of that latter
predicate. The only additional implication is
`nondegenerate_of_re_pos`: if a vector belongs to either radical, its
diagonal value is zero, contradicting strict positivity unless the vector
vanishes. The proof establishes both radical assertions. Conversely, the
invariant positive definite form gives the original unitarizability
condition. The full Harish-Chandra conjunct is retained in both directions.

These definitions apply to a specified form; they do not assert uniqueness
of that form or a unitary globalization theorem. They also do not identify
the supplied real Lie group with analytically constructed real points of an
algebraic group.

## Alignment and semantic gates

The bounded comparisons classify
`IsTopologicalDoubleCover` and `IsHermitianHarishChandraModule` as
**aligned**: in each case the displayed definiens is the literal condition
of the written definition. Direct comparison of the surrounding declaration
families also verifies the smooth-cover predicate, the subgroup restriction
and genuine comparison, and the unitarizable-module equivalence.

- **Formal core:** pass for both entries. Each has explicit mathematical
  definitions and the stated elementary comparison propositions.
- **Non-descriptive:** pass for both entries. The actual defining
  conditions, rather than a description of intended future objects, are
  the principal content.
- **Dependency grounding:** pass for both entries. Cover restriction uses
  `unitary_shimura.covering_subgroups`; the Hermitian entry uses the actual
  Harish-Chandra and invariant-form constituents named in `uses`.
- **Source reference:** pass for the central-cover entry, with ABPTV
  Definition 1.1 and its inverse-image convention. Waived for the Hermitian
  entry because the project explicitly sets
  `sources.require_source_spans: false`; its definitions and proof are
  grounded in the stated existing constituents.
- **Lean link versus alignment:** pass for the independently examined
  declarations. No conclusion is inferred merely from a declaration name
  or a Blueprint marker. Final bidirectional links must list the actual
  principal declarations, and compiler and axiom evidence remain separate.

The deterministic knowledge check completed with **0 errors and 22
warnings** at the reviewed state. The warnings concern the working tree and
previously recorded inherited proof placeholders, rather than errors in
these two entries. No mathematical revision is required within the stated
scope.
