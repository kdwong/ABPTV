# Highest-weight level: Weyl transport in the original double cover

The original highest-weight characterization remains staged and incomplete. The previously outstanding Weyl transport of the original normalized split generators is now proved under the stated semisimple hypotheses.

## Exact scope

Let p be the original smooth central double cover of finite-dimensional real Lie groups. The base has a faithful smooth real matrix representation. The original covering Lie algebra has nondegenerate Killing form and a prescribed split Cartan. A smooth automorphism downstairs, with smooth inverse, induces the specified Lie algebra automorphism upstairs through the actual covering differential. That automorphism negates the split Cartan and has the stated negative-transpose compatibility with every original normalized rank-one homomorphism. No group involution or faithful representation is imposed on the total cover.

For each split root, a reflection on the original Cartan is realized by the exponential of half pi times its original normalized compact generator. The element lies in the identity component of the original inverse-image fixed subgroup. Sign uniqueness of the normalized root homomorphisms then gives the reflected generator, up to sign. Products of these elements realize every split Weyl element on each normalized generator, up to sign.

For an irreducible split root system, any two roots of equal canonical squared length therefore have conjugate normalized generators up to sign under that same original identity component. This includes type G2. The result does not assume a supplied orbit-comparison hypothesis.

A separate root-system theorem proves that equal squared root length characterizes Weyl orbits in every finite irreducible reduced crystallographic root system. Its written statement uses the canonical form; its Lean statement allows an arbitrary positive integral root form over a field of characteristic zero.

## Declarations

`WeylRootLength.lean`, in `AlgebraicGroups/RootData`, proves
`Langlands.RootData.exists_weylGroup_smul_root_eq_iff_rootLength_eq`.

`CoveredRootWeylConjugacy.lean` proves:

- `Langlands.RealCoveringGroups.exists_preimageIdentity_adjoint_eq_root_reflection`;
- `Langlands.RealCoveringGroups.exists_preimageIdentity_conjugates_generators_of_reflection`;
- `Langlands.RealCoveringGroups.exists_preimageIdentity_conjugates_generators_of_weyl`;
- `Langlands.RealCoveringGroups.exists_preimageIdentity_conjugates_generators_of_rootLength_eq`.

The corresponding admitted entries are `root_data.weyl_orbits_by_root_length` and `unitary_shimura.normalized_generators_weyl_transport`, with accepted statements and proofs and aligned formal references. Both umbrella imports and catalogues have been updated.

## Verification

The isolated source checks succeeded. Their reports are `tmp/highest-weight-root-length-weyl-orbit-final-source-20261106.log` and `tmp/highest-weight-covered-weyl-generators-revised-source-20261106.log`. The root-system source retains a warning that two root-system hypotheses are unused by the proof; the original quantified hypotheses were retained. The covering-group source retains an unused-change-tactic warning. Neither warning changes the statement or introduces a proof omission.

The root-system axiom report is `tmp/highest-weight-root-length-weyl-orbit-final-axioms-20261106.log`. The four covering-group axiom reports are together in `tmp/highest-weight-covered-weyl-generators-final-axioms-20261106.log`. Every one of the five declarations has only `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx` or additional custom axiom.

The knowledge check reports zero errors and 28 warnings. The reverse-reference check reports 1645 matching references, 76 Markdown-only references, seven Lean-only references, and zero cross-mismatch. The reports are `tmp/highest-weight-weyl-transport-knowledge-20261106.log` and `tmp/highest-weight-weyl-transport-reverse-20261106.log`.

The separate preview is `tmp/highest-weight-weyl-transport-preview-20261106`. The covering-group entry, root-system entry, and full staged theorem render with 66, 39, and 314 mathematical expressions, respectively. All three have zero mathematical rendering errors and no reported rendering issues. The new root-system and covering-group statements and proofs were inspected visually. The report is `tmp/highest-weight-weyl-transport-render-20261106.json`.

The original full theorem statement and written proof remain unchanged verbatim. Its metadata now records the Weyl-transport prerequisite, and the formal-status discussion records the new comparison. The dated progress entries and offline progress page have been updated. No full project build, commit, or remote publication is asserted. All temporary paths are relative to `C:/Users/kayue/Desktop/ABPTV`.

## Remaining assertions of the full characterization

It remains to construct the appropriate families in every required nonexceptional component and the appropriate tested short-root representatives. The exceptional noncompact short-coroot converses in odd-rank type B and type G2 remain. The componentwise reductive reduction and the actual compact highest-weight application to the original covering group also remain.

The next root argument concerns short roots supported by a self-centralizing family of maximal-length roots. A root orthogonal to that family would give a normalized compact generator in its common centralizer; the split Cartan adjoint then contradicts membership in the selected span. This supplies a geometric condition on the family needed to place a short root in a selected two-root plane. No full characterization is claimed by this record.
