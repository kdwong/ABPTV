---
agent: independent-statement-definition-proof-reviewer
created_at: "2026-10-31T23:57:06+08:00"
targets:
  - unitary_shimura.covering_subgroups
  - unitary_shimura.invariant_hermitian_forms
review_scope: mathematical-statements-and-Lean-source-alignment
compiler_status: not-verified-by-this-reviewer
---

# Independent review of the notation foundations

This review applies the mdblueprint node-review skill, its semantic-audit
rubric, and its review-report schema. The project configuration and topic
catalogue were read. Both child entries have the canonical home topic
`RepresentationTheory.RealCoveringGroups`.

The reviewer ran the deterministic knowledge check on the current sources:
zero errors and 22 warnings. Those warnings concern the dirty working tree
and inherited proof placeholders. The reviewer did not run Lean, a full
build, or an axiom check. The decisions below concern the mathematical
definitions, proofs, and their correspondence with the inspected Lean
source. Successful compilation and axiom evidence remain for the parent
agent to establish before any claim of completed formalization.

## Central covers over subgroups

```yaml
agent: statement-verifier
target:
  node_id: unitary_shimura.covering_subgroups
  path: docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/covering_subgroups.md
decision: accepted
definition_decision: accepted
statement_decision: accepted
proof_decision: accepted
source_alignment_decision: aligned
semantic_audit:
  formal_core: pass
  non_descriptive: pass
  dependency_grounding: pass
  source_reference: pass
  lean_link_vs_alignment: pass
generality:
  reviewed: true
  prompt: "Are continuity of group operations, closedness, or Lie structures needed?"
  verdict: "No. Groups with supplied topologies suffice. The covering hypothesis supplies precisely the required topological condition on the projection."
```

**Statement and definitions.** The projection is a surjective group
homomorphism with distinguished central kernel of order two. The subgroup
inverse image and its topology are explicitly specified. A covering map
is defined through evenly covered neighbourhoods. All additional notions
in the formal core are standard group and topological notions. No wider
Lie-group context is used as an unproved premise.

**Proof.** Surjectivity restricts to the subgroup because a preimage of an
element of that subgroup belongs to its inverse image. Intersecting an
evenly covered neighbourhood and its sheets with the subgroup and its
inverse image preserves the homeomorphisms and their disjointness in the
subspace topologies. The kernel calculation is the original kernel
calculation. The two represented elements remain distinct by the original
nonidentity hypothesis. Closedness of the subgroup is not required.

**Lean correspondence.** In `CoveringSubgroups.lean`, the cover is Ma's
unchanged `AlgebraicDoubleCover`, the inverse image is `C.preimage H`, and
the restricted projection is `C.proj.subgroupComap H`.

- `preimage_proj_surjective` invokes the existing subgroup restriction
  theorem with the original surjectivity hypothesis.
- `preimage_proj_kernel_iff` compares equality of subtype elements with
  equality in the ambient group and then uses Ma's literal `kernel_iff`.
- `preimage_proj_isCoveringMap` is exactly Mathlib's
  `IsCoveringMap.restrictPreimage`, on the existing subgroup subtypes.

The algebraic assertions use only groups. The covering assertion adds only
topologies and the covering-map hypothesis. Thus the Lean source does not
silently require a Lie structure, continuous group operations, or subgroup
closedness. The statement uses the same deliberately general scope.

**Reference and status.** ABPTV Sections 1 and 4 supply the cover and
inverse-image conventions; the abstract restriction result is proved in
this entry rather than attributed to a numbered theorem in ABPTV. The
source gate passes because the source span has specific, appropriate
section locators for those conventions. The node is staged and now lists
its complete module and the three declarations inspected above. Gate 5
passes: their hypotheses and conclusions correspond to the written
statement, and the independent comparison in this report supplies semantic
evidence beyond mere link existence. This decision does not replace the
parent agent's compiler and axiom checks.

## Invariant Hermitian forms

```yaml
agent: statement-verifier
target:
  node_id: unitary_shimura.invariant_hermitian_forms
  path: docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/invariant_hermitian_forms.md
decision: accepted
definition_decision: accepted
statement_decision: accepted
proof_decision: accepted
source_alignment_decision: aligned
semantic_audit:
  formal_core: pass
  non_descriptive: pass
  dependency_grounding: pass
  source_reference: pass
  lean_link_vs_alignment: pass
generality:
  reviewed: true
  prompt: "Do these definitions require finite dimension, a topology, or Harish-Chandra compatibility?"
  verdict: "No. They apply to a complex vector space with a specified group representation and a real Lie algebra acting by complex-linear endomorphisms. Compatibility, smoothness, admissibility, and finite generation are separate conditions."
```

**Definitions.** The entry fixes both actions and specifies conjugate
linearity in the first variable, Hermitian symmetry, both invariance
equations, and strict positivity of the real diagonal value away from
zero. Hermitian symmetry ensures that the diagonal is real. The real
Lie-algebra qualification is essential: the skew-adjoint equation is
required for real infinitesimal generators, not for every element of a
complexified Lie algebra. The entry imposes neither finite dimension nor
an arbitrary topology on the full vector space.

**Literal invariance and adjoint comparisons.** The definition
`IsInvariantHermitianForm` in `InvariantHermitianForms.lean` consists of
Mathlib's `LinearMap.IsSymm` for the existing conjugate-first sesquilinear
form, followed by exactly the two written equations. `h.flip` appears only
in the comparison with `LinearMap.IsAdjointPair`. Expanding the latter
predicate gives the written adjoint equations after interchanging its
dummy variables. In the group comparison, replacing a vector by its
inverse translate proves one direction and replacing it by its translate
proves the converse. In the infinitesimal comparison, moving a summand
across equality and using conjugate linearity at the real scalar -1 proves
both directions. The actual proofs in the source perform those changes
of variables and sign manipulations. Hermitian symmetry is not
unnecessarily assumed for these elementary adjoint comparisons.

**Positive forms and `InnerProductSpace.Core`.** The definition
`IsUnitarizable` quantifies over Mathlib's existing positive scalar-product
structure, not over a basis, a dimension, or a pre-existing norm. Inspection
of Mathlib's definition confirms that `InnerProductSpace.Core` contains an
inner pairing, Hermitian symmetry, additivity, conjugate scalar linearity,
nonnegative real diagonal, and definiteness. It has no completeness or
topological hypothesis.

The theorem `isUnitarizable_iff` explicitly identifies this existing
structure with the literal written existence condition. In its forward
direction, symmetry yields linearity in the second variable and a real
diagonal. Nonnegative diagonal values and definiteness then imply strict
positivity for nonzero vectors. In its reverse direction, the stated
sesquilinearity and Hermitian symmetry give the scalar-product axioms;
strict positivity gives nonnegativity and definiteness, including the
zero-vector case. The same inner pairing retains both invariance
equations. The proof introduces no norm and asserts no completion or
unitary globalization. The compatible real scalar action is precisely
restriction of complex scalars, expressed using `IsScalarTower`.

**Reference and status.** ABPTV Sections 1 and 13 motivate the Hermitian
and unitary terminology. The generic assertions for specified actions
are the definitions written here; they are not represented as a complete
construction of a Harish-Chandra module. The source gate passes for the
specific section locators supporting that motivation and convention. The
node remains staged and now lists its module, the two definitions, and
the four comparison theorems inspected above. Gate 5 passes on the basis
of the explicit correspondence reviewed here, including the scalar-product
comparison, rather than link existence alone. Compiler verification remains
the parent agent's responsibility.

## Remaining scope of the parent notation entry

The revised `notation.md` now distinguishes algebraic simple connectedness
from topological simple connectedness of real points. It gives the
central-isogeny characterization without replacing it by
`SimplyConnectedSpace`. Its Harish-Chandra-module convention specifies
smooth actions on finite-dimensional orbit spans, the differential map
from the compact Lie algebra, covariance through `Ad(p(k))`, and finite
dimensions of intertwiner spaces.

The cited [MIT 18.757 Lecture 5, Definitions 5.1 and 5.7, printed pp. 28
and 30](https://ocw.mit.edu/courses/18-757-representations-of-lie-groups-fall-2023/mit18_757_f23_lec05.pdf)
was inspected independently. Those definitions specify finite multiplicity,
locally finite compact action, infinitesimal compatibility, and finite
generation. The source assumes a connected compact group. The revised
entry explicitly retains full covariance, which is necessary when the
compact group has additional components. This is a standard extension of
the convention, not a claim that the source proves the disconnected case
of any globalization theorem.

The two child entries do not complete the parent entry. The following
objects and comparisons remain to be constructed faithfully: the split
simple algebraic group and its algebraic simple connectedness; topology
and Lie structure on its real points; the Cartan involution and actual
Borel and root-system constructions; the compact smooth action and its
differential; and the Harish-Chandra finite-generation and admissibility
conditions. Existing mathematical KB links do not establish corresponding
Lean proofs. The parent entry should retain its incomplete status and
should not acquire a Lean witness that covers only these two constituents.

## Findings outside this change

Two inherited isogeny statements require separate correction and were not
used as premises in this review:

1. `derived_group_center_adjoint_sc_cover.md`, line 55, identifies the
   kernel of the simply connected cover of the derived group with the
   whole center of the covering group. In general it is only a central
   subgroup. The identity covering of SL(2) already shows that the
   displayed kernel cannot always be its nontrivial center.
2. `central_isogenies.md` reverses the cocharacter-lattice extremes. In
   the semisimple case the coroot lattice is the simply connected
   extreme, and the coweight lattice is the adjoint extreme.

No child node's verification or admission metadata was assigned by this
reviewer. No Lean file was edited. This report is the completed review
handoff; the reviewer stops here.
