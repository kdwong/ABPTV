# Commutator-pairing verification

Date: 2026-10-31.

## Result and scope

`Langlands.RealCoveringGroups.commutatorPairing_spec` proves all clauses of
`unitary_shimura.central_cover_pairing`: evaluation using arbitrary lifts,
multiplicativity in each argument, alternation, and the identity between
the image of the center and the radical. The separate theorem
`commutator_eq_of_proj_eq` also states lift independence explicitly.

The parameters are arbitrary types `G E`, with `CommGroup G`, `Group E`,
and `RealCoveringGroup.AlgebraicDoubleCover G E`. No finiteness, topology,
splitting, or nonlinearity assumption is imposed. The pairing takes values
in the actual subgroup `C.proj.ker`. The radical is defined by the condition
`forall y, commutatorPairing C x y = 1`, before its identification with the
image of the center.

## Sources and versions

- Lean: `4.33.0`, revision `d8b18978322de05a8f3dba51ef03cf5461676c17`.
- Mathlib: `db584cd6d46c92f209a44c0f1c829460d327499d`.
- Ma's repository: `jiajunma/realcoveringgroup`, revision
  `be76493e5a4a835dd723eece3037feb048febff8`.
- Imported module: `RealCoveringGroup.Groups.DoubleCover`.
- New module:
  `LanglandsLean.RepresentationTheory.RealCoveringGroups.CommutatorPairing`.

The external definition and its source file are unchanged. Its
`same_fibre_iff` theorem is used in the lift-independence proof. All nine
pre-existing dependency entries and checkouts retain their previous revisions;
the manifest adds only the pinned covering-group dependency. In particular,
the older transitive revisions in Ma's manifest are not substituted for this
project's prescribed versions. Compatibility was checked for the imported
double-cover module, not for every module of the external project.

## Compiler verification

The unchanged external double-cover module and the new commutator-pairing
module compiled successfully with Lean 4.33, with no errors or warnings.
The new `RealCoveringGroups` and `RepresentationTheory` umbrella modules
also compiled successfully.
The new module contains no `sorry`, `admit`, or custom axiom declarations.
An audit importing the freshly compiled module printed all nine principal
declarations' axiom dependencies. Each uses only a subset of `propext`,
`Classical.choice`, and `Quot.sound`; in particular, none depends on
`sorryAx` or a custom axiom. The complete specification uses exactly those
three standard axioms. Printing its elaborated type also confirmed the
parameters and all five conjuncts stated above.

The principal audit commands, in a file importing the new module, were:

```lean
#print Langlands.RealCoveringGroups.commutatorPairing_spec
#print axioms Langlands.RealCoveringGroups.commutatorPairing_spec
#print axioms Langlands.RealCoveringGroups.map_center_eq_commutatorRadical
```

Checks use `lake env lean` from `lean/`, with explicit output paths below
`.lake/build/lib/lean`; the external module uses its package's corresponding
output directory. The inherited Langlands library has not been subjected to
a full build. This contribution asserts the checked first lemma, not a
formalization of ABPTV Theorems 1.4 or 1.5.

## Statement review and blueprint checks

The independent
[alignment report](unitary_shimura_central_cover_pairing_lean_alignment_2026-10-31T04_27_10_00_00.md)
classifies the complete specification as `aligned`. The review used the
generated declaration bundle, supplemented with the exact module source and
the imported double-cover definition. Compiler corrections only retained the
cover parameter in private auxiliary lemmas and made a subgroup-membership
conversion explicit; the public mathematical statements did not change.

- Structural check: zero errors; 21 inherited proof-placeholder warnings,
  plus the warning for the working tree before commit.
- Reverse references: 122 agreeing links, 69 inherited Markdown-only links,
  zero Lean-only links, and zero cross-mismatches.
- Design lint: the same 15 inherited findings in untouched files; none in
  the new mathematical module.

The local mdblueprint checkout is revision
`5a0878ca0c0d9e0d3904c4bd134b6613b023b449`. Its indexer was locally adjusted
to exclude `.lake` dependency and build directories when indexing this
repository. Every project source remains in scope. Lean itself checks the
imported dependencies normally.

At the original verification checkpoint the lemma remained under `staged/`.
The subsequent [admission decision](abptv-algebraic-admission-2026-10-31.md)
removed the unnecessary dependency on the broader Lie-group notation entry.
The lemma is now under `nodes/RepresentationTheory.RealCoveringGroups/`
with status `proved`; its mathematical statement and Lean proof are unchanged.
