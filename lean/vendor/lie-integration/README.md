# Pinned Lie II dependency for Lean 4.33

## Root classification sources: unverified draft additions

The 85 newly selected Tau Ceti sources for the finite root-system
classification and the standard B, C, and F4 root data are pinned at
`2b5dd6bd4220e96206255421178d4f5b51d963a0`. Their original module names,
copyright notices, and Apache 2.0 license are retained.
`TauCeti-root-classification-SOURCES.json` lists the exact source selection,
upstream blob identifiers, and direct Tau Ceti imports. Existing package
sources were preserved.

These additions have **not** been compiled or admitted as local proof
dependencies. The upstream Lean version is 4.36.0-rc2; this project remains
on Lean 4.33.0. Compatibility adaptation and all verification are deferred
under the user's instruction to draft the entire highest-weight level proof
before checking it. Earlier verification statements below concern the
previously selected sources only.

This external package preserves the transitive proof sources of
`LieGroups.LieII` from [Ramiro Lafuente's lean-LieGroups](https://github.com/ramlaf/lean-LieGroups/tree/a8a082a47a0be44919942743a941c6b46bd07649),
including the required [DifferentialGeometry sources](https://github.com/ramlaf/differential-geometry/tree/e5037f9aab11133255430d9d7bc4137ef29df238).
The original namespaces, authorship, and Apache 2.0 licenses are retained.
The package contains 50 LieGroups modules, 29 DifferentialGeometry modules,
and 19 TauCeti modules for the rank-one eigenspace theorem.
It does not copy the unrelated Lie III, Ado, or Whitehead developments.

The upstream sources prescribe Lean 4.34.0-rc2. `compatibility.patch`
records the adaptations for this project's existing Lean 4.33.0 and
Mathlib revision. They replace smoothness-order simplifications by explicit
proofs and remove the newer tangent-fibre cast where Lean 4.33 identifies
the fibres definitionally. A homeomorphism transfers local path connectedness
through its open embedding using the existing Lean 4.33 theorem.
The theorem statements retain their original
mathematical scope. No axiom or proof placeholder is added.

`SOURCE-PINS.json` records the exact upstream revisions and SHA-256 hashes
of the original and adapted files. `dependency-graph.json` records the
selected transitive module dependencies. The main project uses this as a
local external dependency, so a future checkout needs neither the temporary
survey directories nor a different Lean version. The external source files
retain their upstream organization; they are not Langlands library modules.

The principal result is `LieGroups.existsUnique_smoothHom_of_lieHom`.
It integrates a Lie algebra homomorphism from a simply connected,
finite-dimensional Hausdorff real Lie group with a boundaryless model.
It does not assert descent from the universal cover to SL2, nor an algebraic
root homomorphism for an arbitrary reductive group.

Validation and the application to the original SL2 universal cover are
recorded in `docs/knowledge/reviews/abptv-lie-integration-2026-11-02.md`
in the containing Langlands repository.

## Rank-one representation theory

The transitive sources of `TauCeti.Algebra.Lie.Sl2.Spectrum` are reused at
revision `634a8ec47d4dcde270b20916368f5ab2497ab353`. The upstream package
prescribes Lean 4.36.0-rc1. Its classification, rank-one complete
reducibility, and integer eigenspace decomposition were checked with this
project's Lean 4.33 and pinned Mathlib. `TauCeti-compatibility.patch`
records the source adaptations and `TauCeti.LICENSE` preserves its license.

The adaptations use the earlier names of conditional-expression lemmas,
the earlier additive torsion-freeness class, and the earlier tensor-product
and set-like inclusion lemmas. An explicit reflexive equality completes
an earlier-version elaboration step. The formula for the rank of a special
linear Lie algebra is restricted to a nontrivial coefficient ring, because
Lean 4.33 Mathlib assigns a different `finrank` to modules over a trivial
ring. This restriction is automatic over every field and does not restrict
the complex representation theorem used by the Langlands application.

This part is the finite-dimensional rank-one representation theory needed
to prove the two-pi identity before descent from the universal covering
group. It does not assert that the original algebraic group has already
been supplied with a faithful smooth representation.

## Groups of units

`LieGroups.LinearLieAlgebra` from the same pinned LieGroups revision
identifies the actual tangent Lie algebra of the group of units with
the commutator algebra of the ambient complete normed real algebra.
Its preferred tangent identification is proved to equal the actual
differential of `Units.val`. The sole source adaptation names the local
smoothness instance; it is recorded in
`units-lie-algebra-compatibility.patch`. The checked source closure now
contains 98 modules: 50 LieGroups, 29 DifferentialGeometry, and 19 TauCeti.

## Algebraic embedding

The checked transitive sources of
`TauCeti.Algebra.AlgebraicGroup.Representation.Embedding` are included at
the same pinned TauCeti revision. All 66 TauCeti modules and one small
Mathlib compatibility module compiled against the existing Lean 4.33
and pinned Mathlib. The application to the original Langlands algebraic
group scheme has only the standard axioms. The package now contains
165 modules: 50 LieGroups, 29 DifferentialGeometry, 85 TauCeti, and one
Compat module. No existing dependency revision was changed.

The adaptations add the older tensor induction principle's zero cases,
use the older set-like order API, and use the older bundled-hom coercions.
Two unrelated pullback lemmas and one unrelated coefficient-change
lemma, none referenced in the required proof closure, were excluded.
Four empty pointwise-evaluation instances of classes absent from the
older Mathlib were excluded; pointwise evaluation is still proved by
the existing explicit lemmas. The helper `IsUnit.map_ringInverse` is
extracted from Mathlib revision
`2cabef97b63d3275776b8b060d802de6a6fa1055`, retaining its authorship
and license and using the older hom-class coercion spelling. All
adaptations and extractions are recorded in
`TauCeti-algebraic-embedding-compatibility.patch` and `SOURCE-PINS.json`.
The full embedding statement is unchanged, for arbitrary fields and
affine finite-type group schemes, without characteristic, smoothness,
connectedness, or supplied-embedding assumptions.


## Automatic smoothness

The checked transitive sources of
`TauCeti.Geometry.Lie.AutomaticSmoothness` are included at the same
pinned TauCeti revision. Its statement is unchanged: every continuous
homomorphism between finite-dimensional real Lie groups is smooth.
Its complete proof uses only propext, Classical.choice, and Quot.sound.
No smoothness or integrating-map hypothesis was added. The package
contains 220 recorded source modules, including 52 further TauCeti
modules and three compatibility modules. The root Mathlib and all ten
original dependency revisions remain unchanged.

The older manifold derivative API is used with its original tangent
identifications. Two pointwise tangent regularity lemmas and the
constant smooth-action classes and elementary instances are extracted
from Mathlib revision 2cabef97b63d3275776b8b060d802de6a6fa1055, with
authorship and license retained. The vector-valued chain rule follows
directly from the pinned Mathlib manifold chain rule. Two unrelated
locally closed image lemmas absent from the required proof were
excluded. All adaptations, extractions, hashes, and imports are
recorded in the automatic-smoothness compatibility patch,
SOURCE-PINS.json, and dependency-graph.json.

## Reductive derived Lie algebras

The characteristic-zero reductive decomposition and nondegeneracy of
the derived ideal are checked at the same pinned TauCeti revision.
The required proof has 13 external modules, two already present; the
package now has 231 recorded source modules. All ten original root
dependency revisions remain unchanged.

The quotient Lie homomorphism and its elementary identities are
extracted from Mathlib revision
2cabef97b63d3275776b8b060d802de6a6fa1055 on the unchanged quotient
carrier. The earlier quotient equivalence proof uses the corresponding
explicit equality depth, and pointwise subtraction and scalar action
use the older explicit formulas.

The central-ideal complement used by the reductive decomposition has
a direct checked adjoint Casimir proof. The Casimir acts as the identity
on the adjoint module of a Killing Lie algebra. For a central ideal with
Killing quotient, its action on the original Lie algebra is zero on the
ideal and induces the identity on the quotient; its image is an ideal
complement. The two local proof modules retain the original algebra,
quotient, module and Casimir constructions. The full reductive theorem
statements are unchanged. This is a mathematical proof substitution,
recorded explicitly in the compatibility patch; it adds no hypothesis
or axiom. All five principal source assertions have only propext,
Classical.choice and Quot.sound. No highest-weight classification is
included in this addition.


## Verified relative PBW sources

The fifteen sources listed in `TauCeti-pbw-SOURCES.json` are selected from
Tau Ceti commit `83769e442d55cda9d85b3927a93b286831c595ff`. Their original
module names, authorship and Apache 2.0 notices are preserved.
`TauCeti-pbw-compatibility.patch` records the adaptations to the existing
Lean 4.33.0 and Mathlib revision.

The complete PBW basis and `LieSubalgebra.mulEquiv` identify the tensor
product of the ordinary enveloping algebras of complementary free Lie
subalgebras with the ordinary ambient enveloping algebra by multiplication.
The polynomial representation supplies the linear-independence proof.

All seventeen required modules, including two unchanged local
prerequisites, were checked with the ordinary Lean kernel. All 401 owned
declarations use only standard axioms. This supplies the relative PBW
theorem needed for the outstanding zero-intersection assertion in the
Section 5 Harish-Chandra projection.
