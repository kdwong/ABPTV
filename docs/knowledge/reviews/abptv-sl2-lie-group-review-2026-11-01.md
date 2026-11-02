---
agent: independent-definition-proof-reviewer
target:
  node_id: unitary_shimura.sl2_lie_group
  path: docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/sl2_lie_group.md
decision: accepted
created_at: "2026-11-01"
semantic_audit:
  formal_core: pass
  non_descriptive: pass
  dependency_grounding: pass
  source_reference: pass
  lean_link_vs_alignment: pass
generality:
  reviewed: true
  prompt: Is the smooth Lie group constructed on the existing matrix carrier and topology, without assuming an atlas or a tangent Lie identification?
  verdict: The actual coordinate open embedding generates the charted space and manifold. Actual coefficient and group-operation smoothness is proved. The actual tangent Lie algebra is not identified with the existing matrix Lie algebra in this entry.
---

# Independent review of the actual real special linear Lie group

The complete `Sl2LieGroup.lean` source and the thirteen-declaration staged
entry are accepted. The source attribution correctly identifies standard
Lie-theoretic background used by ABPTV after (4.3), p. 710, and after (4.7),
p. 711, without inventing a numbered theorem in the paper.

The coordinate map retains the original determinant-one matrix and its
original topology. It records the first column and the existing Iwasawa
unipotent parameter. The determinant equation makes the squared column
length nonzero. The actual inverse matrix has determinant one, and the
two inverse identities are proved by that equation and field arithmetic.
All denominators are explicitly nonzero on the open coordinate domain.
Continuity in both directions gives the stated homeomorphism. No new
matrix-group carrier, topology, or group operation is supplied.

The existing singleton-chart construction applied to that open embedding
supplies the actual charted space and smooth manifold. It does not assume
their existence. The first-column entries and unipotent parameter are
smooth coordinate projections. The inverse formulas express the remaining
entries as rational functions whose denominators never vanish. This proves
smoothness of all actual coefficients. Conversely, smooth coefficients
give a smooth coordinate map; the existing open-embedding theorem gives
smoothness into the constructed manifold. The two directions prove the
explicit coefficient criterion.

Actual multiplication has polynomial coefficients, and actual inversion
is the adjugate because the determinant is one. The coefficient criterion
therefore proves both smoothness assertions on the original group.
The literal trigonometric rotation is smooth by the same criterion. The
coordinate model is ordinary real three-space and is not a replacement
group or an independently supplied Lie algebra.

The thirteen principal references match their home markers. The named
charted-space, manifold and Lie-group instances are explicit. The focused
compilation and combined imported axiom/application check pass. Every
axiom set is a subset of `propext`, `Classical.choice`, and `Quot.sound`.
The direct application identifies the actual rotation with its canonical
exponential in the constructed structure, using the existing exponential
and actual curve derivative. No source-smoothness hypothesis is supplied.
Records outside the repository are
`tmp/abptv-sl2-lie-group-axioms-integration.log` and the combined
`tmp/root-rotation-continuation-all-axioms.log`.

No equivalence of Lie algebras follows merely from dimension three. The
comparison between the actual tangent bracket and the existing trace-zero
matrix bracket remains unproved, as the source and node state explicitly.
The result also does not construct a connected covering group or integrate
root Lie homomorphisms. Admission is recommended only for the stated
constructed Lie-group structure and its proved comparisons.
