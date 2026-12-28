---
agent: independent-statement-definition-proof-reviewer
created_at: "2026-11-01"
targets:
  - unitary_shimura.notation
  - unitary_shimura.real_points_lie_structure
  - unitary_shimura.borel_cartan_comparison
  - unitary_shimura.connected_double_cover_existence
review_scope: revised-conditional-definition-and-retained-theorem-goals
compiler_status: parent-declarations-not-compiled-by-this-reviewer
---

# Review of the revised ABPTV notation definition

The revised parent is accepted as a definition on supplied compatible
objects. This decision does not establish that those objects can be
constructed from the algebraic assumptions. The three retained theorem
goals state those remaining assertions and have no completed proofs in
this review.

The inspected parent sources are `Notation.lean`, `CompactTypes.lean`,
`RootParameters.lean`, `AlgebraicSubgroupNotation.lean`, and the new
`IsConnectedLieGroupDoubleCover` declaration in `CentralDoubleCover.lean`,
all under `lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/`.
The parent links exactly 32 declarations: twelve subgroup declarations,
three compact-type declarations, thirteen Lie-subalgebra and parameter
declarations, three radical-point declarations, and the connected-cover
predicate. Their full variable contexts were inspected.

The underlying algebraic-group, split-torus, central-isogeny, central-cover,
Hermitian-form, and Harish-Chandra-module definitions were also inspected
for their use in the revised parent. Earlier detailed reviews of unchanged
foundations remain applicable. This reviewer authored the new
`UnipotentRadical.lean` dependency; the discussion of its provenance below
does not purport to be an independent review of that author's own work.
The parent reports a separate independent review of that dependency.

The mdblueprint node-review skill, semantic-audit rubric, project
configuration, and canonical topic catalogue were consulted. A
deterministic check through the prepared mdblueprint environment reported
zero errors and 21 inherited Lean-placeholder warnings in this review's
snapshot. The output is
`C:/Users/kayue/Desktop/ABPTV/tmp/abptv-notation-definition-knowledge-check.log`.
This reviewer did not compile the other authors' 32 parent declarations
or their combined integration example. Such compiler evidence is a
separate verification step.

## Conditional parent definition

```yaml
agent: statement-verifier
target:
  node_id: unitary_shimura.notation
  path: docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/notation.md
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
  notes: "Acceptance concerns the explicitly conditional definition and its elementary lemmas. It does not prove the three separately retained construction and comparison goals. The 32 Lean links were checked against full source contexts rather than accepted from link existence alone."
generality:
  reviewed: true
  prompt: "Does the revised entry define the notation on the specified actual carriers, with all compatibility assumptions stated, without claiming unconditional constructions?"
  verdict: "Yes. The scope is the simply connected almost-simple split real setting of the principal ABPTV construction. Compatible Lie structures, differential-range identifications, the splitting Cartan hypotheses, a Borel-compatible base, the radical condition, and compactness of the specified inverse-image subgroup are supplied. The general reductive case with a nontrivial Lie-algebra center is not claimed by the Killing-form root construction."
```

**Algebraic assumptions.** The split real algebraic-group predicate applies
geometric almost-simplicity, algebraic simple connectedness, and existence
of a split geometrically maximal torus to the same original scheme and
group law. Its maximality condition is tested on the actual extension to
the complex field, against all geometric tori. It is not maximality merely
among real split tori.

The revised simple-connectedness sentence now matches the actual
predicate: the source of a central isogeny is any smooth geometrically
connected affine algebraic group, and the map is finite, flat, and
surjective as a morphism of schemes, with central kernel on every test
scheme. Real-point surjectivity and topological simple connectedness are
not substituted for these algebraic conditions. The statement does not
silently use an unproved equivalence between different source scopes.

**Real points and subgroup notation.** The point carrier and its
regular-function topology are fixed. A finite-dimensional compatible Lie
structure on this same carrier is an explicit additional choice. The
subgroup definitions use the original group law, actual automorphism,
subgroup image, intersection, and inherited topology. The fixed subgroup
is the existing equalizer of the automorphism and identity. The subgroup
$`A`$ is literally $`B\cap\theta(B)`$, and $`M`$ is its intersection with that
fixed subgroup. The image of the identity component of the actual subtype
$`A`$ is exactly the stated $`A^0`$.

The two elementary subgroup lemmas are correct in their stated generality.
Involutivity interchanges the two factors defining $`A`$, proving stability
and the asserted membership equivalence. The equality $`M=B\cap K`$ needs
only that elements of $`K`$ are fixed, so the formal theorem correctly
requires no involutivity. The identity-component inclusion is the original
subgroup inclusion. None of these proofs asserts that $`A`$ is a split
Cartan subgroup or that $`K`$ is maximal compact.

**Unipotent radical and its real points.** The coordinate Hopf structure
in the new radical dependency is Mathlib's structure derived from the
given group object through its canonical affine identification. The
unipotence definition supplies no unrelated coordinate coalgebra. Its
finite-dimensional comodules and the equation $`\rho(v)=v\otimes1`$ are the
representation-theoretic definition stated explicitly in Milne,
Sections 6.45--6.46 and Chapter 14(b). Smoothness and geometric
connectedness are imposed on radical candidates separately from
unipotence. Greatestness is with respect to the existing subobject order,
and normality is tested on all schemes over the ground field.

For a Borel subgroup object $`B`$ and a subgroup object $`U`$ inside $`B`$, the
radical condition is imposed inside $`B`$. It does not assert that $`U`$ is
normal in the ambient group $`G`$. `unipotentRadicalRealPoints` uses the
actual composite $`U\to B\to G`$. Its membership theorem is literal
factorization through those inclusions. The final inclusion proof uses
`mem_subgroupSchemePoints_iff` and associativity to conclude $`N\subseteq B`$.
The helper is meaningful for arbitrary subgroup objects; the parent
context separately requires the supplied object $`B`$ to be the specified
real Borel. No radical existence theorem is inferred from this definition.

**Actual subgroup Lie algebras.** `IsSubgroupLieAlgebra` requires the actual
subtype inclusion to be smooth, its actual derivative at the identity to
be injective, and its derivative range to equal the given Lie
subalgebra's underlying submodule. The resulting equivalence is explicitly
a linear equivalence constructed from this derivative. No detached linear
inclusion or different tangent-space carrier is introduced. The parent
accurately calls these identifications linear; it does not assert a new
formal theorem that this equivalence preserves Lie brackets.

`subgroupParameterEquiv` is precomposition with the inverse of this
differential-induced linear equivalence. Its direction and evaluation
formula match the stated parameters on the actual subgroup tangent space.
The supplied manifold structures use the inherited subgroup topologies.
Their construction and compatibility with algebraic real points remain
explicitly separate assertions.

**Roots, positivity, and complex parameters.** The canonical construction
`LieAlgebra.IsKilling.rootSystem` is used on the specified actual Cartan
subalgebra of the given ambient Lie algebra. Finite dimension,
nondegeneracy of the Killing form, the Cartan condition, and
triangularizability are retained. Thus the statements do not extend the
Killing-form criterion silently to reductive Lie algebras with centers.

`rootsInLieSubalgebra` is precisely root-space containment in the specified
subalgebra. The parent requires that subalgebra to be the actual
differential image of $`B`$. `IsBorelPositiveSystem` compares the positive
roots of an existing base with this very containment subset. It does not
assert that an arbitrary subalgebra defines a positive system or that such
a compatible base has been constructed.

The Weyl action on complex-valued real-linear parameters is complex
linear. If $`c_w`$ denotes the existing contravariant coweight map, the
formal formula is $`(w\nu)(H)=\nu(c_wH)`$. Since
$`c_{uv}=c_v\circ c_u`$, pullback is a representation in the stated order.
With the conventional left action on the Cartan space defined by
$`wH=c_w^{-1}H`$, this is the stated inverse-pullback convention. The
reflection formula uses the actual root and coroot. Conjugation by
`subgroupParameterEquiv` gives the formula on the actual subgroup tangent
space, including the inverse differential equivalence in the coroot term.
These conclusions do not identify Lie roots with algebraic-torus
characters without a separate comparison theorem.

**Covers, compact types, and modules.** The smooth-cover predicates retain
Ma's original extension, projection, and distinguished two-element
kernel. `IsConnectedLieGroupDoubleCover` adds connectedness of the same
total group to the existing smooth-cover predicate. It makes no existence
or uniqueness claim. The restricted cover uses the original distinguished
kernel element, so genuineness has the stated meaning.

The compact-type definition uses the existing smooth irreducible
finite-dimensional complex representations and their existing
isomorphisms. It takes the quotient by that actual isomorphism relation.
The equality theorem correctly proves equivalence with existence of an
isomorphism in `FDRep`. The refreshed parent explicitly includes
smoothness both in its compact-type definition and in the multiplicity
quantifier.

The Harish-Chandra definition retains smooth local finiteness,
admissibility, covariance, compatibility with the actual derivative of
the finite-kernel compact map, and finite generation for the existing
universal-enveloping-algebra action. In the stated application this map
is the actual restricted covering projection followed by inclusion into
$`G`$. The Hermitian predicates use the real restriction of the given
complexified tangent Lie action, distinguish nondegeneracy from
positivity, and retain the full Harish-Chandra condition. No unitary
globalization theorem is claimed by those definitions.

## Retained theorem goals

For each entry below, the statement is an acceptable mathematical target.
The proof decision records the absence of a completed construction or
comparison proof. It is not an admission recommendation.

```yaml
agent: statement-verifier
target:
  node_id: unitary_shimura.real_points_lie_structure
  path: docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/01_introduction/real_points_lie_structure.md
decision: accepted
statement_decision: accepted
proof_decision: gap
semantic_audit:
  formal_core: pass
  non_descriptive: pass
  dependency_grounding: pass
  source_reference: pass
  lean_link_vs_alignment: not_applicable
generality:
  reviewed: true
  verdict: "The actual point group and regular-function topology are fixed; construction of the compatible Lie structure, tangent comparison, Killing property, connectedness, and smoothness of induced algebraic maps remain required."
```

```yaml
agent: statement-verifier
target:
  node_id: unitary_shimura.borel_cartan_comparison
  path: docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/01_introduction/borel_cartan_comparison.md
decision: accepted
statement_decision: accepted
proof_decision: gap
semantic_audit:
  formal_core: pass
  non_descriptive: pass
  dependency_grounding: pass
  source_reference: pass
  lean_link_vs_alignment: not_applicable
generality:
  reviewed: true
  verdict: "The specified Borel, Cartan involution, actual point subgroups, and actual differential images are retained. Embedded subgroup structures, maximal compactness, split-Cartan identification, radical existence, positive-system existence, and the compact structure on the inverse-image subgroup remain theorem obligations."
```

```yaml
agent: statement-verifier
target:
  node_id: unitary_shimura.connected_double_cover_existence
  path: docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/01_introduction/connected_double_cover_existence.md
decision: accepted
statement_decision: accepted
proof_decision: gap
semantic_audit:
  formal_core: pass
  non_descriptive: pass
  dependency_grounding: pass
  source_reference: pass
  lean_link_vs_alignment: not_applicable
generality:
  reviewed: true
  verdict: "Existence and uniqueness up to an isomorphism over the given actual real group are stated in the simply connected almost-simple split scope. The definition of a connected cover proves neither assertion."
```

The algebraic-character comparison mentioned in the Borel--Cartan entry
also remains an obligation. Merely specifying that a comparison must use
the actual inclusions does not supply that comparison. The three goals
must retain their staged, unproved status unless separate proofs are
provided. Their separation preserves the original mathematical assertions
rather than converting them into completed consequences of the new
conditional vocabulary.

## Inherited findings outside the change

The older topic `reductive_groups.unipotent_groups` includes two claims
that must not be used to justify the new definition in its general
characteristic scope:

1. It builds connectedness into unipotence. In characteristic $`p`$, the
   constant group $`\mathbb Z/p\mathbb Z`$, embedded in $`\mathbb G_a`$ by
   $`x^p-x=0`$, is unipotent and disconnected. Connectedness is therefore
   a separate condition, as in the new radical predicate.
2. It states that every commutative unipotent group in characteristic
   $`p`$ is annihilated by $`p`$. The length-two Witt group is a
   counterexample: over $`\mathbb F_p`$ its group of rational points is
   cyclic of order $`p^2`$.

These are inherited source findings. This review changes neither that
older entry nor any other source node to conceal the discrepancy. The
new definition instead follows the cited fixed-vector formulation with
its actual coordinate Hopf algebra.

## Decision and boundary

The revised conditional parent definition and the proofs of its stated
elementary consequences are accepted. The inspected parent Lean
declarations correspond to that revised scope. This is a completion of
the definitions for supplied compatible data, not a proof of the old
unconditional real-point, subgroup, root-comparison, or covering
constructions. No node status, verification metadata, or admission
decision is changed by this review.
