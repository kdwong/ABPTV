---
agent: independent-geometric-subgroups-reviewer
targets:
  - reductive_groups.geometric_borel_definition
  - reductive_groups.geometric_almost_simple_definition
decision: accepted
semantic_audit:
  formal_core: pass
  non_descriptive: pass
  dependency_grounding: pass
  source_reference: pass
  lean_link_vs_alignment: pass
---

# Review of geometric Borel and almost-simple group definitions

Date: 2026-11-01.

This is an independent source-level review of `GeometricSubgroups.lean`
and the two written entries named above. Successful compilation and axiom
checks remain separate evidence. This report does not admit either entry.

## Existing carriers and algebraic hypotheses

Every ambient group is the existing `Grp (Over (Spec K))` object, and
every subgroup is its existing `Subobject`. All smoothness, affineness,
local finite-type, and geometric-connectedness conditions apply to the
actual structure morphism. Affineness together with local finite type
gives the finite-type condition stated in the written entries.

`toIsAlgebraicGroup` uses the existing project aggregation with the
given object's actual group law and structure morphism. It does not
choose a second group law on the underlying scheme. A subgroup's
closedness is the actual closed-immersion property of its inclusion.

Solvability is tested on the actual point group only after retaining
the stated smooth affine algebraic hypotheses and requiring the ground
field to be algebraically closed. Normality, in contrast, is the existing
all-test-scheme normality condition, not normality merely in the group of
ground-field points.

## Borel maximality and ambient scope

`IsBorelSubgroup A P` explicitly includes the ambient smooth connected
algebraic-group condition. Its second conjunct is Mathlib's `Maximal`
predicate on the specified closed smooth connected solvable subgroup
property. In particular, maximality includes membership in that class;
it does not assert only a comparison condition for a possibly inadmissible
subgroup. Maximality is with respect to the actual subobject order.

The written entry restricts its ambient group to the same connected
setting. It does not claim a definition for arbitrary disconnected
linear algebraic groups. The comparable-Borel lemma is exactly the
antisymmetry consequence of this maximality predicate.

## Semisimplicity, finite center, and actual base change

The semisimplicity predicate is triviality of all smooth connected
solvable closed normal subgroup schemes, with the ambient smooth
connected algebraic hypotheses retained. The almost-simple predicate
includes this semisimplicity condition, actual noncommutativity of the
group object, and the assertion that every smooth connected closed
normal subgroup is trivial or the whole group. Its companion theorem
extracts the semisimplicity conjunct literally.

These definitions do not exclude finite central subgroup schemes:
normal subgroups are excluded only within the specified smooth connected
class. There is no requirement that the scheme-theoretic center be
trivial, and no abstract-simple-group condition on real points occurs.

The geometric predicates keep the field extension and an algebraic-closure
instance explicit. `IsAlgClosed K` is obtained from that actual closure.
The ambient group is the existing categorical pullback under
`Spec.map (algebraMap k K)`, and the subgroup is the corresponding
`baseChangeSubgroup` of the original inclusion. Maximality is tested over
the algebraically closed extension, against all eligible subobjects there.
No hypothetical replacement geometric group is supplied. Independence
of the selected algebraic closure is not asserted.

## Source checks

Conrad's [*Reductive Group Schemes*](https://math.stanford.edu/~conrad/papers/luminysga3.pdf),
Section 1.1, Definition 1.1.5, p. 8, gives the algebraically closed
point-group solvability convention in the smooth linear algebraic setting.
The paragraph following Theorem 1.1.8, p. 9, gives Borel maximality in
connected solvable algebraic subgroups. These directly support the
specified scope. The SGA 3 XIV, Definitions 4.1 and 4.5, references
retained in the entry identify the broader geometric convention; this
review does not certify a general relative Borel theory over arbitrary
base schemes.

Milne's [correction to Definition 19.7, p. 399](https://www.jmilne.org/math/Books/iag2errata.html)
explicitly retains semisimplicity in the almost-simple definition, and
distinguishes the further trivial-center condition. The source and written
entry both retain the correction. The implementation does not conflate
the two conventions.

## Semantic gates and boundaries

- **Formal core:** pass. The predicates specify actual group schemes,
  subgroup schemes, geometric hypotheses, and their quantifiers.
- **Non-descriptive:** pass. The definitions are literal conditions on
  existing objects and morphisms, not new carriers satisfying unspecified
  comparison properties.
- **Dependency grounding:** pass. Closedness, all-test normality, subgroup
  order, and base change use the existing subgroup-scheme constituent;
  smoothness and connectedness use Mathlib scheme predicates.
- **Source reference:** pass within the explicitly stated smooth
  algebraically closed and geometric scope, with Milne's corrected
  semisimplicity condition retained.
- **Lean link versus alignment:** pass for the linked declaration
  families, subject to separate compiler and axiom checks.

No revision of the mathematical definitions is required. Existence or
conjugacy of Borel subgroups, independence of the algebraic closure,
descent, classification, and comparisons with abstract real-point
simplicity are not established by these definitions.
