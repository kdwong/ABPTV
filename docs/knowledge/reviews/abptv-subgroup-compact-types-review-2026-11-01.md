---
agent: independent-statement-and-proof-verifier
target:
  node_id: unitary_shimura.notation
  path: docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/notation.md
scope:
  - "The K, A, M, and identity-component definitions and elementary subgroup lemmas"
  - "Compact types as isomorphism classes of smooth irreducible finite-dimensional representations"
  - "The mathematical statements and honest proof status of the three separated theorem goals"
decision: accepted
created_at: "2026-11-01"
inputs:
  - docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/notation.md
  - docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/01_introduction/real_points_lie_structure.md
  - docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/01_introduction/borel_cartan_comparison.md
  - docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/01_introduction/connected_double_cover_existence.md
  - lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/Notation.lean
  - lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/CompactTypes.lean
  - lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/SmoothLocallyFinite.lean
summary: "The actual subgroup constructions and compact-type quotient match the revised conditional definition. The three separated existence and comparison statements are mathematically appropriate and remain unproved theorem goals."
semantic_audit:
  formal_core: pass
  non_descriptive: pass
  dependency_grounding: pass
  source_reference: pass
  lean_link_vs_alignment: pass
  notes: "The comparison uses the actual defining expressions and proofs. It does not infer alignment or completion from declaration links. The theorem goals claim no Lean witnesses."
generality:
  reviewed: true
  prompt: "Do the definitions retain the actual groups and topologies, and distinguish supplied compatible structures from their existence?"
  verdict: "The subgroup formulas work for any group automorphism, with involutivity imposed only where needed. The identity component uses the inherited subgroup topology. Compact types use smooth irreducible objects of the existing FDRep category. The parent explicitly supplies compatible Lie structures and additional tangent hypotheses; their derivation from the algebraic assumptions is left to the three separate theorem goals."
proof_verification:
  decision: accepted
  scope: "Only the elementary subgroup lemmas and the compact-type equality criterion in the two reviewed Lean modules"
  gaps: []
separate_goal_review:
  mathematical_statements: accepted
  proof_status: unproved
  retain_status: staged
admission: not_performed
---

The review is independent of the authors of `Notation.lean` and
`CompactTypes.lean`. It is confined to the clauses and theorem goals listed
above; it is not a review of every declaration linked to the parent node.

The fixed subgroup is the existing equalizer of the given automorphism and
the identity homomorphism. The subgroup \(A\) is the intersection of \(B\)
with its actual image under the automorphism. The subgroup \(M\) is exactly
\(A\cap K\). These statements retain the original group law, subgroup order,
and inclusion maps. The membership criterion for \(A\) correctly uses an
element of \(B\) mapping to the given element; it does not replace the image
by an inverse image without justification.

For an involution, applying the automorphism interchanges the two factors
of \(B\cap\theta(B)\), proving both stability and the stated membership
criterion. For an arbitrary automorphism, a fixed element of \(B\) already
belongs to \(\theta(B)\), proving \(M=B\cap K\) without an unnecessary
involutivity assumption. The identity component is formed in the actual
subgroup \(A\) with its inherited topology and then mapped into the original
group by the actual subtype inclusion. Its stated containment is therefore
the literal containment in \(A\). None of these elementary arguments claims
that \(A\) is a split Cartan subgroup or that \(K\) is maximal compact.

The compact-type definition uses the existing category `FDRep ℂ K`. The
selected objects have precisely the previously defined smoothness property
and the existing irreducibility property. The real scalar action is
restriction of the given complex scalar action; it is not an additional
module structure. The full subcategory and its isomorphism setoid are
existing constructions. Its quotient is consequently an actual set of
isomorphism classes. The equality criterion is exact: an isomorphism in the
full subcategory gives an isomorphism of the original representations, and
every isomorphism of two selected representations lifts to that full
subcategory. The revised parent now explicitly requires *smooth*
irreducible representatives, also in the finite-multiplicity test. No
unproved automatic-smoothness assertion is used to exclude discontinuous
abstract representations.

The parent definition now states its conditional scope explicitly. A
compatible smooth structure is supplied on the same real-point group with
the given topology and group law. The additional tangent nondegeneracy,
Cartan, and triangularization conditions are explicit assumptions. This is
a definition under supplied compatible structures; it is not a proof that
the original algebraic hypotheses provide those structures and conditions.
Relative to the original unconditional setting, those derivations remain
mathematical obligations and cannot be treated as completed by admission
of the conditional definition.

The three separated theorem goals preserve those obligations:

- `unitary_shimura.real_points_lie_structure` concerns a Lie structure on
  the same regular-function-topologized real points, the algebraic tangent
  comparison, nondegeneracy of the Killing form, and connectedness.
- `unitary_shimura.borel_cartan_comparison` retains actual embedded subgroup
  structures, maximal compactness, identification of the full intersection
  with a split maximal torus, the splitting Cartan condition, the positive
  root-system assertion, the unipotent radical, and the compact covering
  subgroup. These are not conclusions of the elementary intersection
  formulas.
- `unitary_shimura.connected_double_cover_existence` concerns existence of
  a connected smooth central double cover and uniqueness up to a Lie-group
  isomorphism over the given base group. It neither asserts equality of
  chosen presentations nor follows from the definition of a cover.

These statements have the appropriate scope for the split algebraically
simply connected almost-simple real groups in ABPTV. Each explicitly states
that no completed Lean proof is supplied. They remain staged goals; this
report does not recommend admitting them as proved results.

The recorded checks for the reviewed subgroup and compact-type declarations
contain only the standard axioms `propext`, `Classical.choice`, and
`Quot.sound`, or subsets thereof. The current deterministic knowledge-base
check completed with zero errors and twenty-one warnings concerning existing
placeholders in unrelated declarations. No node status or verification
metadata was changed by this review.
