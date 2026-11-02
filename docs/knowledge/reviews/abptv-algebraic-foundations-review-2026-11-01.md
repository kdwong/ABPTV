---
agent: independent-statement-definition-proof-reviewer
created_at: "2026-11-01"
targets:
  - affine_group_schemes.real_points_topology
  - reductive_groups.central_isogeny_definition
compiler_status: not-verified-by-this-reviewer
---

# Independent review of the real-points and central-isogeny foundations

This review applies the mdblueprint node-review instructions and their five
semantic gates. The project configuration, topic conventions, two staged
entries, and the complete corresponding Lean source files were inspected.
The deterministic knowledge check reports zero errors and 22 warnings from
the dirty working tree and inherited proof placeholders. The check output
is retained outside the repository as
`tmp/abptv-algebraic-foundations-review-check.log`.

The reviewer did not compile these two modules or check their axioms. The
following decisions concern mathematical validity and the correspondence
between the written assertions and the actual Lean source. Compiler and
axiom certification remain the parent agent's separate responsibility.

## The regular-function topology on real points

```yaml
agent: statement-verifier
target:
  node_id: affine_group_schemes.real_points_topology
  path: docs/knowledge/staged/AlgebraicGroups.AffineGroupSchemes/real_points_topology.md
decision: accepted
definition_decision: accepted
statement_decision: accepted
proof_decision: accepted
lean_source_alignment_decision: aligned
semantic_audit:
  formal_core: pass
  non_descriptive: pass
  dependency_grounding: pass
  source_reference: waived
  lean_link_vs_alignment: pass
generality:
  reviewed: true
  prompt: "Is affineness required for the definition or all continuity assertions, and is a group-homomorphism hypothesis required for every induced continuous map?"
  verdict: "No. The topology and its continuity criterion are defined without affineness. Affineness is used for separation, Hausdorffness, and joint continuity of multiplication. Any morphism over the real base gives the stated continuous map; preservation of group operations is an additional hypothesis for the induced group homomorphism."
```

**Evaluation and topology.** The carrier remains the project's existing
`points ℝ G ℝ`. Pullback along a real point maps a global regular function
to a global section on Spec of the real field. The direction of
`Scheme.ΓSpecIso (.of ℝ)` used in `realPointsEvaluation` is the map from
these global sections to the real field, as required. Thus evaluation is
evaluation of the actual regular function, not a choice of a coordinate
or a function on the underlying Zariski point set.

`realPointsTopology` is precisely the topology induced by the map into
the product of copies of the usual real field indexed by global regular
functions. The point type is unchanged, and the module's topology instance
is local. This is an explicitly available topology rather than a new
global convention that could silently replace a later manifold topology.

**Universal property and separation.** Continuity of each evaluation
follows from continuity of a product projection. The equivalence
`continuous_realPoints_iff` is exactly the induced-topology continuity
criterion followed by the product continuity criterion. For an affine
target, a scheme morphism is determined by pullback on global sections.
Consequently `realPointsEvaluation_injective` correctly proves separation
of real points; the real-spectrum global-section isomorphism is injective
in this argument. The induced topology of an injective map into a
Hausdorff product is Hausdorff, which is the assertion of
`realPoints_t2Space`. The generic topology, evaluation, and induced-map
continuity assertions do not require affineness.

**Variance and induced maps.** For an arbitrary morphism over the real
base, real points map by postcomposition. Pullback of a regular function
is contravariant, giving exactly
`realPointsEvaluation H (p ≫ f) u = realPointsEvaluation G p (f.left.appTop u)`.
The source theorem `realPointsEvaluation_postcomp` has this direction, and
`continuous_realPoints_postcomp` uses it with the continuity criterion.
No `IsMonHom` assumption occurs in these generic continuity assertions.

The group-preserving case is treated separately: `realPointsMap` uses
the existing Yoneda group-valued functor, and the remaining application,
evaluation, and continuity assertions identify that existing group
homomorphism with the same postcomposition. The inversion morphism of a
group scheme is in general not a group homomorphism. Appropriately,
`continuous_realPoints_inv` applies continuity for an arbitrary scheme
morphism, rather than assuming an invalid group-homomorphism property.

**Joint multiplication continuity.** The final source additionally proves
`continuous_realPoints_mul` for affine G. It identifies coordinates of
actual real points on a Hopf spectrum using the existing
`Spec.mapMulEquiv`, whose multiplicative structure is convolution. The
coordinate-evaluation comparison uses naturality of the canonical
global-section isomorphism. For a fixed tensor, its evaluation against two
real points is continuous by algebraic tensor induction on zero, pure
tensors, and sums. Pure-tensor evaluation is a product of continuous
scalar evaluations. Applying this to the comultiplication of a coordinate
proves joint multiplication continuity on the Hopf spectrum. No finite
generation hypothesis is needed: every algebraic tensor is a finite sum
of pure tensors.

Mathlib's affine group-scheme/Hopf-spectrum equivalence supplies a group
scheme isomorphism and its inverse. Both give continuous maps on the
existing point carriers by the generic postcomposition theorem. The
group-homomorphism laws then transport joint continuity to the original
supplied group object. This is a proved comparison, not a replacement of
the original point group. `realPoints_isTopologicalGroup` combines this
result with the earlier inversion-continuity theorem. Together with
affine Hausdorffness, this proves the final written Hausdorff
topological-group assertion. The topology remains opt-in.

**Semantic gates.** The entry states the complete mathematical topology,
its universal property, separation hypothesis, and continuity assertions;
these are its primary content. The point-group notions are grounded in
the existing functor-of-points dependencies, and evaluation and topology
are defined in the body. The reference gate is waived under the project's
explicit `sources.require_source_spans: false` setting; no precise source
span is supplied in this entry. Gate 5 passes because this report compares
the definitions, quantifiers, assumptions, and proofs with the actual
fifteen linked declarations. The metadata currently claims only pending
alignment, not a completed formal proof on the strength of a link alone.

**Remaining obligations.** Agreement with a finite affine-coordinate
embedding, a manifold structure, and a Lie-group structure remain separate
assertions. Joint multiplication continuity and the topological-group
condition are now established for affine G in the source and written
proof. For an affine
scheme of finite type, the expected comparison with usual real-coordinate
topology follows mathematically from finite algebra generators and
continuity of polynomial evaluation, but that comparison still requires
a formal theorem. On a nonaffine scheme global regular functions need
not separate real points; the entry makes no assertion to the contrary.
Its topology should therefore not be described as the usual analytic
real-points topology in that generality.

## Central isogenies and the simple-connectedness condition

```yaml
agent: statement-verifier
target:
  node_id: reductive_groups.central_isogeny_definition
  path: docs/knowledge/staged/AlgebraicGroups.ReductiveGroups/central_isogeny_definition.md
decision: accepted
definition_decision: accepted
statement_decision: accepted
proof_decision: not_applicable
lean_source_alignment_decision: aligned
semantic_audit:
  formal_core: pass
  non_descriptive: pass
  dependency_grounding: pass
  source_reference: waived
  lean_link_vs_alignment: pass
generality:
  reviewed: true
  prompt: "Is centrality tested on the full group-scheme kernel, and does the final predicate silently replace semisimplicity by a weaker assertion?"
  verdict: "Centrality is tested on all test schemes, including nonreduced schemes. The last predicate explicitly defines a central-isogeny condition for smooth geometrically connected algebraic groups; interpreting it as the ordinary algebraic simple-connectedness condition is restricted to semisimple groups. It does not assert that an arbitrary group satisfying the predicate is semisimple."
```

**Central kernel.** The actual declaration `HasCentralKernel` uses the
existing group of morphisms from an arbitrary object of `Over S` to the
source group scheme. The natural transformation `yonedaGrp.map` is
covariant in the group-scheme homomorphism and sends a point to its
postcomposition with that homomorphism. Evaluating it at `op T` therefore
gives exactly the map from G(T) to H(T). Its kernel is compared with the
center of G(T), as in the mathematical definition. Testing all schemes,
rather than just real, geometric, or reduced points, retains centrality
of possibly nonreduced finite subgroup schemes. No replacement group
scheme or replacement point-group construction is introduced.

**Central isogeny.** `IsCentralIsogeny` is exactly the conjunction of
`IsFinite f`, `Flat f`, scheme-theoretic `Surjective f`, and the preceding
central-kernel condition. Mathlib's `Surjective` refers to the underlying
map of topological spaces of schemes, not to surjectivity of real points.
For a flat morphism this is the faithfully flat condition used in the
entry. The convention of a finite faithfully flat central isogeny is
explicit, including over general base schemes.

**Simple connectedness.** `IsAlgebraicallySimplyConnected` retains the
project's existing algebraic-group condition on both source and target,
together with their smoothness and geometric connectedness over the
field. It quantifies homomorphisms over that same field and concludes
`IsIso f` for every central isogeny onto the specified target. It asserts
neither topological simple connectedness nor an existence theorem for
covering groups.

For a semisimple target, a finite central isogeny from a smooth
geometrically connected algebraic group has semisimple source: after
passing to an algebraic closure, its connected solvable radical maps to
a connected solvable normal subgroup of the semisimple target, hence
trivially; that radical is then finite and, being a smooth connected
algebraic group of dimension zero, is trivial. Consequently quantifying
over all such source algebraic groups gives the ordinary semisimple
central-isogeny simple-connectedness condition. In characteristic zero,
in particular over the real field used in ABPTV, this agrees with the
ordinary algebraic simply connected semisimple convention. This argument
explains the stated interpretation; the Lean file does not claim a
formal comparison theorem with a separate semisimple predicate.

**Semantic gates and current links.** The exact predicates and their
scope are the primary mathematical content. The algebraic groups are
grounded in the existing algebraic-group dependency, and the central
kernel, central isogeny, and central-isogeny simple-connectedness condition
are all defined in the body. The reference gate is waived by the project
setting; there is no source span in this entry. The initial snapshot did
not have a Lean-link block. In the subsequent amendment on 2026-11-01,
the reviewer checked the newly added links to `HasCentralKernel`,
`IsCentralIsogeny`, and `IsAlgebraicallySimplyConnected` in the module
already reviewed above. They correspond to exactly the three definitions
whose quantifiers and scope were inspected. Gate 5 therefore passes on
the strength of this independent source comparison, rather than mere link
existence. No compiler or axiom certification is added by this amendment.

**Remaining obligations.** No general semisimple, reductive, or split
algebraic-group predicate is constructed here. Existence or uniqueness of
a simply connected cover, root-datum characterizations, and the formal
semisimple comparison remain separate theorems. Likewise, a central
isogeny need not be surjective on real points. The new predicates should
not be used to infer such real-point surjectivity or an analytic covering
property.

## Review conclusion

The mathematical definitions and assertions in these two entries are
accepted in the scopes stated above, and their actual Lean source is
semantically aligned. These decisions do not certify compilation or
admission. No node status, verification metadata, Lean source, commit,
or remote repository was changed by this reviewer. The bounded alignment
inputs are written outside the repository for independent deterministic
validation by the parent agent.
