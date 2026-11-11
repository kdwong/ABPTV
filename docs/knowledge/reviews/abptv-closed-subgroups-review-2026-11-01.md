---
agent: independent-statement-definition-proof-reviewer
created_at: "2026-11-01"
targets:
  - affine_group_schemes.closed_normal_subgroups
review_scope: mathematical-statements-and-Lean-source-alignment
compiler_status: not-verified-by-this-reviewer
---

# Independent review of closed and normal subgroup schemes

The reviewed sources are
`docs/knowledge/staged/AlgebraicGroups.AffineGroupSchemes/closed_normal_subgroups.md`
and `lean/LanglandsLean/AlgebraicGeometry/AlgebraicSubgroup.lean`. This review
applies the mdblueprint node-review skill, its five semantic gates, and its
statement and proof review criteria. The canonical topic is
`AlgebraicGroups.AffineGroupSchemes`.

The deterministic knowledge check, invoked through the prepared mdblueprint
environment, reported zero errors and 21 warnings. Its complete output is
recorded outside the repository at
`C:/Users/kayue/Desktop/ABPTV/tmp/abptv-closed-subgroups-knowledge-check.log`.
These warnings concern inherited Lean placeholders.
This reviewer did not compile the reviewed Lean module or inspect its
compiled axiom dependencies. The decisions below concern mathematical
validity and correspondence with the full inspected source.

```yaml
agent: statement-verifier
target:
  node_id: affine_group_schemes.closed_normal_subgroups
  path: docs/knowledge/staged/AlgebraicGroups.AffineGroupSchemes/closed_normal_subgroups.md
decision: accepted
definition_decision: accepted
statement_decision: accepted
proof_decision: accepted
source_alignment_decision: aligned
semantic_audit:
  formal_core: pass
  non_descriptive: pass
  dependency_grounding: pass
  source_reference: waived
  lean_link_vs_alignment: pass
  notes: "The arbitrary-base point functor is defined in the body. Source spans are optional in the project configuration. All twelve public declarations are linked; semantic correspondence was inspected independently of link existence."
generality:
  reviewed: true
  prompt: "Do the predicates and elementary results hold over arbitrary base schemes, with arbitrary test schemes, without smoothness, affineness, or finite-type assumptions?"
  verdict: "Yes. The ambient category is the existing category of group objects over the given scheme. Closedness is the actual closed-immersion property of the inclusion; normality is quantified over every test scheme. The base-change construction applies to every morphism of base schemes. No stronger stability result is asserted."
```

## Definitions and hypotheses

The use of an existing `Subobject A`, for
`A : Grp (Over S)`, is a faithful expression of a subgroup scheme.
No replacement group-scheme or subgroup type is introduced. The defining
inclusion is the actual categorical monomorphism `P.arrow`.

`subgroupSchemePoints A P T` is the range of the homomorphism on
`T`-points induced by that inclusion. Consequently,
`mem_subgroupSchemePoints_iff` expresses literal factorization of the
given point through the inclusion, with no closure or density operation.
`IsClosedSubgroupScheme` asks that the underlying morphism of schemes be
a closed immersion. `IsNormalSubgroupScheme` asks that this point subgroup
be normal for every `T : Over S`. Testing every scheme over the base is
essential: the predicate is not restricted to ground-field points,
geometric points, or real points. This is the standard functor-of-points
normality condition.

The older dependency `affine_group_schemes.points_functor_definition`
describes points over a field. The reviewed body explicitly defines
$G(T)=\operatorname{Hom}_S(T,G)$ for an arbitrary base and arbitrary test
scheme, including its group law induced by the group-scheme operations.
Therefore the stronger generality of this node does not rely on an
unstated generalization of that older entry.

## Proofs and correspondence

The proof of injectivity first uses that the forgetful functor from group
objects to schemes over $S$ preserves monomorphisms. After this step,
cancellation of the underlying inclusion gives injectivity on every
represented point group. The written proof now states this step, and
`subgroupSchemePoints_injective` performs exactly this cancellation.

`subgroupSchemePoints_mono` uses the actual factorization associated to an
inequality of subobjects. The factorization equation
`Subobject.ofLE_arrow` proves the required inclusion of ranges.
`subgroupSchemePoints_top` uses the isomorphism representing the whole
subobject. `subgroupSchemePoints_bot` uses the initial group object and
the unique morphism to the terminal object of the underlying slice
category, proving that its only represented point is the identity.

`isClosedSubgroupScheme_top` follows because the underlying inclusion is
an isomorphism. The two normality results reduce to normality of the
whole and trivial subgroups of an arbitrary group. The source correctly
does not assert that the trivial subgroup scheme is closed over every
base without an additional separation hypothesis.

For a morphism $f:S'\to S$, `baseChangeSubgroup` applies the existing
functor `(Over.pullback f).mapGrp` to the actual inclusion and takes its
existing subobject. The private proof
`baseChange_preservesMonomorphisms` establishes that this morphism is
still a monomorphism. Its argument uses preservation of pullbacks by the
underlying pullback functor, preservation and reflection of the relevant
limits by the forgetful functor on group objects, and the standard
pullback criterion for preservation of monomorphisms. Thus the resulting
subobject belongs to the actual base-changed group object, rather than
an independently supplied group scheme.

The node's Lean block names exactly twelve public declarations: the
three point/closedness/normality definitions, the membership,
injectivity, monotonicity, whole-point and trivial-point theorems, the
whole-closedness and two normality theorems, and `baseChangeSubgroup`.
The full hypotheses and conclusions of these declarations match the
body. The private preservation lemma is used in the proof and is not
presented as a separate public result.

## Remaining obligations and recommendation

No preservation of closedness or normality under base change is proved
or claimed in this entry. Compatibility of subgroup points with base
change, a comparison with conjugation factorization as a scheme morphism,
and stronger geometric subgroup results are separate theorems. The
current definitions and twelve stated elementary constructions and
properties are complete within their stated scope.

The mathematical definitions, statements, proofs, and source
correspondence are accepted. Compiler verification and axiom evidence
remain the responsibility of the final formal verification step. This
report changes no node status and makes no admission decision.
