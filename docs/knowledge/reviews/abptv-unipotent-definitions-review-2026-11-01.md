---
agent: independent-unipotent-definitions-reviewer
targets:
  - reductive_groups.unipotent_radical_definition
  - unitary_shimura.notation
decision: accepted
created_at: "2026-11-01"
inputs:
  - lean/LanglandsLean/AlgebraicGroups/ReductiveGroups/UnipotentRadical.lean
  - docs/knowledge/staged/AlgebraicGroups.ReductiveGroups/unipotent_radical_definition.md
  - lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/AlgebraicSubgroupNotation.lean
semantic_audit:
  formal_core: pass
  non_descriptive: pass
  dependency_grounding: pass
  source_reference: pass
  lean_link_vs_alignment: pass
generality:
  reviewed: true
  prompt: "Are unipotence and greatestness conditions on the actual algebraic group, with normality in the correct ambient group and actual subgroup-point inclusions?"
  verdict: "Yes, in the stated affine-algebraic ambient scope. The general greatestness predicate does not itself assert ambient algebraicity. The notation application supplies the actual Borel ambient group. No radical-existence or field-extension theorem is asserted."
---

# Review of unipotent groups, radicals, and their real-point notation

This independent statement and elementary-proof review covers the seven
public declarations in `UnipotentRadical.lean` and the three declarations
in `AlgebraicSubgroupNotation.lean`. The latter review concerns only the
unipotent-radical point subgroup and its inclusion statements; it is not
an alignment or admission of the entire `unitary_shimura.notation` entry.
The mdblueprint node-review rubric was applied. Compilation, axiom checks,
final declaration links, and admission remain separate obligations.

## Rational representations and unipotence

The written convention identifies a rational representation with a right
comodule over the coordinate Hopf algebra. The formal predicate uses the
existing project `Comodule`, with coaction into the given vector space
tensored with that coordinate algebra, and its existing coassociativity
and counit conditions. It does not use an arbitrary abstract
representation of the group of ground-field points as a substitute for a
rational representation.

The coordinate ring is the actual `Γ(G, ⊤)` of the given scheme. Its
algebra structure is the existing Mathlib structure induced by the actual
structure morphism. Its Hopf structure is the canonical Mathlib instance
for the actual affine group scheme. That instance transports the given
group object through `G.isoSpec.asOver`, uses the existing fully faithful
`algSpec`, and applies the categorical Hopf-algebra equivalence. No second
coalgebra, Hopf law, or unrelated coordinate presentation is supplied.

`IsUnipotentAlgebraicGroup k G` quantifies existing `FGModuleCat k`
objects, hence finite-dimensional vector spaces over the field, together
with their actual coordinate-ring comodules. Its nonzero-space hypothesis
is `Nontrivial V`; its conclusion is exactly the existence of a vector
different from zero satisfying the coaction equation with the unit of
the coordinate ring. This is the written fixed-vector definition.

The quantifiers introduce no arbitrary algebraic structures on a new
carrier. They use the existing bundled finite-dimensional module and
comodule objects. The finite-dimensional restriction is deliberate and
supported by the cited source; no additional characteristic or
algebraic-closure hypothesis is needed for this definition.

## Subgroup schemes and the radical condition

`IsSmoothConnectedUnipotentSubgroup k A P` requires the actual inclusion
of `P` to be a closed immersion and its actual structure morphism to be
smooth, affine, locally of finite type, and geometrically connected. The
algebraic-group instance used for unipotence is constructed from precisely
the existing subgroup object's group law. The existential variable is a
proof of these stated properties, not a quantified replacement carrier or
an independently chosen group structure.

`IsUnipotentRadical k A U` uses the existing subobject order and
`IsGreatest`. Thus it asserts both that `U` is a candidate and that every
candidate is contained in `U`. The candidate condition includes actual
closedness, smoothness, geometric connectedness, unipotence, and normality
on every test-scheme point group of `A`. It is stronger than merely being
a maximal candidate, exactly as the written definition requires.

The two projection theorems extract the candidate and normality
conditions. The containment theorem applies the greatestness assertion.
The uniqueness theorem applies greatestness in both directions and then
antisymmetry. These elementary proofs agree with the written proof.

The general `IsUnipotentRadical A U` predicate does not itself assert
that the ambient group object `A` is affine or algebraic. The review of
the usual unipotent radical is within the written affine-algebraic
ambient context. In the notation application the ambient group is the
already specified Borel group scheme, so that context is supplied. The
predicate is not a theorem deriving ambient algebraicity from a proposed
radical. Over the real field the stated smooth geometrically connected
version is the intended usual smooth connected radical. No existence or
base-change compatibility assertion is formalized by these definitions.

## The actual subgroup of real points

`AlgebraicSubgroupNotation.lean` starts with the original real scheme,
an actual Borel subobject `B` of its existing group object, and an actual
subobject `U` of `B`. The hypothesis that `U` satisfies the radical
condition is imposed inside `B`, rather than inside the whole ambient
group. In particular, it does not incorrectly require the Borel's
unipotent radical to be normal in the entire group.

`unipotentRadicalRealPoints` takes the image of the composite
`U.arrow ≫ B.arrow` under the existing `yonedaGrp` evaluation at
`specOver ℝ ℝ`. Its result is an existing `Subgroup` of the original
`points ℝ G ℝ`. The two original inclusions and the original real-point
carrier are retained; no alternate point set or new radical group is
introduced.

The membership comparison is literal factorization through those two
inclusions. The containment theorem regards the same point of `U` as a
point of `B` by composition with its inclusion, providing precisely the
witness for membership in the existing Borel point-image subgroup.
Associativity is the only required comparison. Neither statement claims
that every arbitrary point of the Borel is in the radical.

## Source verification

[Milne, *Algebraic Groups* (2022), 6.45–6.46, p. 135](https://www.jmilne.org/math/Books/iAG2022.pdf#page=146),
gives the fixed-vector unipotence convention and the greatest connected
normal unipotent subgroup convention. [Chapter 14(b), p. 280](https://www.jmilne.org/math/Books/iAG2022.pdf#page=291),
states the comodule fixed-vector equation and explicitly explains that
finite-dimensional representations suffice. These precise passages were
independently inspected. They support the mathematical convention used
here, rather than a criterion invented from the available formal objects.
The real-point notation is the Borel-radical convention already stated in
the ABPTV notation entry, with its original source reference retained.

## Semantic gates

- **Formal core:** pass. Unipotence is a fully quantified fixed-vector
  condition; the radical is a greatest specified closed normal subgroup;
  its real points are the literal image of the composite inclusions.
- **Non-descriptive:** pass. The entries contain actual defining
  conditions and the elementary containment and uniqueness propositions.
- **Dependency grounding:** pass. The existing comodule, canonical affine
  group-scheme Hopf structure, subgroup schemes, all-test normality,
  smooth algebraic subgroup predicate, and Yoneda point maps are reused.
- **Source reference:** pass. The Milne page and section locators support
  the definition and its precise finite-dimensional comodule convention.
- **Lean link versus alignment:** pass for the ten declarations within
  this report's scope. The principal unipotence predicate was also
  examined through its Python-generated bounded description. Mere
  Blueprint markers are not treated as evidence, and this report does not
  certify the remaining assertions of the broad notation entry.

The deterministic knowledge check completed with 0 errors and 22 warnings
at the reviewed state. The warnings concern the working tree and previously
recorded inherited proof placeholders.

No mathematical revision is required within the stated scope. Existence of
the radical, comparison after field extension, decomposition of a Borel
into its torus and radical, and analytic subgroup structure are separate
theorems.
