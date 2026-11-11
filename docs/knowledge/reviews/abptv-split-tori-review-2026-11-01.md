---
agent: independent-statement-and-proof-verifier
targets:
  - node_id: tori.split_torus_scheme
    path: docs/knowledge/staged/AlgebraicGroups.Tori/split_torus_scheme.md
    decision: accepted
    alignment: aligned
  - node_id: reductive_groups.split_maximal_torus_definition
    path: docs/knowledge/staged/AlgebraicGroups.ReductiveGroups/split_maximal_torus_definition.md
    decision: accepted
    alignment: aligned
  - node_id: unitary_shimura.split_real_group_definition
    path: docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/split_real_group_definition.md
    decision: accepted
    alignment: aligned
decision: accepted
created_at: "2026-11-01"
summary: "The split-torus, geometric maximality, and split simply connected almost-simple real-group predicates retain the stated group schemes and group laws. The accompanying torus proofs establish the stated conclusions."
inputs:
  - docs/knowledge/staged/AlgebraicGroups.Tori/split_torus_scheme.md
  - docs/knowledge/staged/AlgebraicGroups.ReductiveGroups/split_maximal_torus_definition.md
  - docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/split_real_group_definition.md
  - docs/knowledge/nodes/AlgebraicGroups.Tori/split_torus.md
  - docs/knowledge/nodes/AlgebraicGroups.AffineGroupSchemes/group_algebra_scheme.md
  - lean/LanglandsLean/AlgebraicGroups/Tori/SplitTorusScheme.lean
  - lean/LanglandsLean/AlgebraicGroups/Tori/SplitTorus.lean
  - lean/LanglandsLean/AlgebraicGroups/Tori/Torus.lean
  - lean/LanglandsLean/AlgebraicGroups/ReductiveGroups/SplitMaximalTorus.lean
  - lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/SplitRealGroup.lean
  - lean/LanglandsLean/AlgebraicGroups/ReductiveGroups/CentralIsogeny.lean
semantic_audit:
  formal_core: pass
  non_descriptive: pass
  dependency_grounding: pass
  source_reference: pass
  lean_link_vs_alignment: pass
  notes: "All five verdicts apply to each of the three targets. The complete defining expressions and proofs were compared; declaration links alone were not treated as alignment evidence."
generality:
  reviewed: true
  prompt: "Are the lattices existing finite free integer modules, and is maximality tested against all torus subgroups after actual extension to an algebraic closure?"
  verdict: "Yes. The torus definitions are over arbitrary fields and specified field extensions. Geometric maximality uses all subobjects of the actual extended group, including those not descended from the ground field. The real-group conjunction specializes the same scheme and group law to the standard real-to-complex extension. No reductivity is inferred merely from the existence of a torus."
proof_verification:
  decision: accepted
  gaps: []
admission: not_performed
---

The definitions and accompanying mathematical proofs were reviewed independently
of their authors. The primary reference for geometric maximality is Conrad,
[*Reductive Group Schemes*](https://math.stanford.edu/~conrad/papers/luminysga3.pdf),
Definition 3.2.1 and Proposition 3.2.2, printed
pp. 91–92. The beginning of Section 5.1, printed p. 136, explicitly gives the
field case of splitness as existence of a split geometrically maximal torus.
The discussion there also identifies a split torus with \(D_k(M)\) for a finite
free integer module \(M\). [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3),
Introduction and Definition 1.1, pp. 701–702,
gives the split, simple, and algebraically simply connected assumptions used by
the third target.

The predicate `IsSplitTorus` quantifies an existing `FGModuleCat ℤ` object and
the property `Module.Free ℤ M`. Finite generation is part of that existing
object. It does not quantify a new carrier together with independently chosen
group and module structures. Its concluding isomorphism is an isomorphism in
the existing category of group objects over the field. The target has exactly
`splitTorusOver` as its over-object and exactly
`diagGroupOver.instGrpObj` as its group law. Thus the defining sentence is
precisely isomorphism to the existing \(D_k(M)\), including its specified group
law. The identity and composition arguments establish the stated invariance
results. Extension to a field uses the actual pullback functor on group objects.

The proposition concerning coordinate algebras has the direction asserted in
the node. The existing split-torus-algebra hypothesis supplies the free finite
character lattice and bijectivity of its canonical character evaluation.
`splitTorusPresentation` turns this very bialgebra homomorphism into a bialgebra
isomorphism. The proof `hopfPointsIso` uses precomposition with the isomorphism
and its inverse. Its multiplication identity is the existing compatibility of
convolution with bialgebra homomorphisms. Naturality is precomposition on the
same point groups. Fully faithful Yoneda then gives an isomorphism between the
existing group schemes, with their existing transferred group laws. The proof
of `isSplitTorus_spec` therefore reaches exactly the target in `IsSplitTorus`.
It neither uses nor claims an unproved converse. In particular, no completion
of the older coordinate-characterization placeholders is being inferred.

The predicate `IsGeometricMaximalTorus` retains an explicit algebraic-closure
hypothesis. Its maximality statement is in the subobject order of the actual
base-changed ambient group. Every competing subobject over the algebraic
closure is allowed, subject only to closedness and the split-torus condition
there. It is not restricted to subgroups descended from the ground field.
`HasSplitMaximalTorus` requires in addition that the original subgroup already
be split over the ground field. The two resulting propositions follow from
membership in `Maximal`, its maximality condition, and the canonical
`baseChangeSubgroupIso`. The latter compares the chosen representative of the
base-changed subobject with the actual pullback of the original subgroup.
The comparison is an isomorphism, not an unproved equality of representatives.

The third predicate is a literal conjunction of geometric almost-simplicity,
algebraic simple connectedness, and existence of a split geometrically maximal
torus. Both uses of `Grp.mk` retain the given over-object and the group law
already supplied by `IsAlgebraicGroup`. The algebraic-simple-connectedness
predicate uses that same scheme and law; its explicit hypotheses retain
smoothness and geometric connectedness. The local algebraic-closure instance
uses the standard extension \(\mathbb R\subseteq\mathbb C\). The geometric
almost-simple condition permits a finite center. No topological simple
connectedness is substituted, and no analytic manifold or Lie-group structure
on the real-point carrier is asserted by this conjunction.

The bounded declaration bundles locate the three principal definitions and
report no local placeholders. The complete defining expressions were also
read for this definition review. The recorded axiom checks for the nine
split-torus declarations and five maximal-torus declarations contain only
`propext`, `Classical.choice`, and `Quot.sound`. Compilation and axiom evidence
for the final real-group source are recorded separately by the parent agent.
The current deterministic knowledge-base check completed with zero errors and
twenty-one warnings concerning existing placeholders in unrelated declarations.
No node status or verification metadata was changed by this review.

The results are accepted for the stated scope. Independence of the specified
algebraic closure, existence and conjugacy of maximal tori, and the compatible
smooth Lie-group structure on algebraic real points are not conclusions of
these definitions or proofs.
