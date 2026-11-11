# Foundations for the ABPTV notation entry

The mathematical target is `unitary_shimura.notation`. This record distinguishes
the completed constituents from the foundations still needed for its full scope.
It records the initial covering and Hermitian constituents. The subsequent
[continuation record](abptv-remaining-foundations-verification-2026-11-01.md)
contains the completed Cartan, real-points topology, and Harish-Chandra definitions
and supersedes the outstanding-work list at this initial checkpoint.

## Existing sources and reuse

The current upstream `Langlandsproject/Langlands` main branch was inspected at
`64203c5ffe43d9cb599d3b13b68237fbae150c77`, which agrees with the available
local `upstream/main`. The local ABPTV changes build on that source. The
prescribed Lean version is 4.33.0 and Mathlib is pinned at
`db584cd6d46c92f209a44c0f1c829460d327499d`. Ma's dependency remains pinned at
`be76493e5a4a835dd723eece3037feb048febff8`.

| Notion | Existing declaration retained |
|---|---|
| Algebraic group | `Langlands.AlgebraicGeometry.IsAlgebraicGroup` |
| Real points | `Langlands.AlgebraicGeometry.points ℝ G ℝ` |
| Split torus | `Langlands.Tori.IsSplitTorusAlgebra` |
| Root and coroot systems | `RootPairing`, `RootDatum`, `RootPairing.IsRootSystem` |
| Weyl group | `RootPairing.weylGroup` |
| Fixed subgroup | `MonoidHom.eqLocus` |
| Intersections and identity component | `Subgroup` intersections and `Subgroup.connectedComponentOfOne` |
| Central double cover | `RealCoveringGroup.AlgebraicDoubleCover` |
| Subgroup inverse image | `AlgebraicDoubleCover.preimage` |
| Restricted projection | `MonoidHom.subgroupComap` |
| Covering map | `IsCoveringMap` |
| Genuineness | `AlgebraicDoubleCover.IsGenuine` |
| Representation | `Representation`; finite-dimensional representations use `FDRep` |
| Hermitian form | `V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ` with `LinearMap.IsSymm` |
| Adjoint pair | `LinearMap.IsAdjointPair` |
| Positive scalar products | `PreInnerProductSpace.Core` and `InnerProductSpace.Core` |
| Enveloping algebra | `UniversalEnvelopingAlgebra` and `Module.Finite` |

No new algebraic-group, double-cover, subgroup-preimage, representation, or
Hermitian-form type is introduced. The only new predicates combine the
existing actions and forms by the literal mathematical invariance conditions
and the existence of an invariant positive inner product.

## Mathematical scope

`CoveringSubgroups.lean` proves surjectivity, the exact two-element kernel,
and the covering property for the existing restricted projection. It does
not require closedness of the subgroup. Its topological assertion works
with supplied topologies and does not require a smooth structure.

`InvariantHermitianForms.lean` treats a given group action and a real Lie
algebra acting by complex-linear endomorphisms. The adjoint-pair comparisons
reverse the arguments only when interfacing with Mathlib's linear-first
adjoint convention. Unitarizability uses the existing `InnerProductSpace.Core`,
without choosing a basis or a topology on the full representation space.

The full notation entry is not identified with these partial constituents.
The following connections remain to be constructed:

1. Algebraic splitness, simplicity, and algebraic simple connectedness for the
   actual group, using its existing scheme and group-object structure.
2. The topology and smooth Lie-group structure of its real points.
3. A Cartan involution, a Borel subgroup, and the actual root and coroot
   systems attached to the group.
4. Smooth locally finite compact-group actions, their differential, and its
   compatibility with the Lie-algebra action.
5. Admissibility and finite generation for the resulting Harish-Chandra module.

The standard Harish-Chandra-module convention is checked against
[MIT 18.757, Lecture 5, Definition 5.7, p. 30](https://ocw.mit.edu/courses/18-757-representations-of-lie-groups-fall-2023/mit18_757_f23_lec05.pdf).
That source treats a connected compact group; the notation entry retains
the explicit covariance condition needed when a component group is present.
The passage from algebraic unitarizability to unitary globalization remains
a separate theorem.

## Verification method

Lean LSP tools are not exposed in this session, so focused compiler checks
are used on the new files. No full build is used for ordinary proof iteration.
The legacy `lean-sorry-crusher` skill is absent from the local installation
and from the current upstream skill package under that name. This contribution
introduces fresh definitions and elementary comparison results, with no
unfinished proof placeholders to fill.

## Admission decision (2026-11-01)

The independent [mathematical and source-alignment review](abptv-notation-foundations-review.md)
accepts both constituents. Separate bounded alignment reports were validated
and written by `tools.knowledge.lean_alignment` for each declaration family.
The referee admits `unitary_shimura.covering_subgroups` as `proved` and
`unitary_shimura.invariant_hermitian_forms` as `formalized`. Both are under
`nodes/RepresentationTheory.RealCoveringGroups/`.

The deterministic admission procedure passed schema, generality,
verification, independent-review, and dependency checks. It was run with
`--dry-run` before native file moves to preserve the project's required
dotted topic directory. No mathematical condition was weakened or bypassed.
The broad `unitary_shimura.notation` entry remains staged and has no partial
Lean witness attached to its full statement.

`InvariantHermitianForms.lean` compiled without diagnostics using a focused
`lake env lean -o ...` check. `CoveringSubgroups.lean` compiled without
diagnostics using the targeted build of that module (8708 dependency jobs,
with the existing dependencies reused). The initial direct cover-module
check was replaced after unusually slow broad-import discovery; no proof
or source definition was changed to avoid a compiler error.

The four Hermitian comparison theorems were imported and their axioms checked.
Each uses only `propext`, `Classical.choice`, and `Quot.sound`. There is no
unfinished proof or additional axiom in either new source file. Final
checks of the cover results use only `propext` for surjectivity and the
kernel characterization, and `propext`, `Classical.choice`, and `Quot.sound`
for covering restriction. The `RealCoveringGroups` umbrella also compiled
successfully with both new imports. The reverse-reference check reports
138 matching declarations, 69 inherited Markdown-only references, no
Lean-only references, and no cross-mismatches. The final knowledge check
has zero errors and 22 inherited/working-tree warnings. Design lint has
the same 15 inherited findings, with none in a touched file.

The independent review also records two inherited isogeny statements whose
lattice or kernel descriptions need correction. They were not used as
premises and remain outside this change. No new partial algebraic-group
predicate was introduced in their place.

## Local preview checks

All 284 generated mathematical node pages were inspected programmatically:
every graph entry has its page, the configured project title is present,
and no unresolved Lean-source markers or emphasis tags within TeX were found.
The two new entries each have dependency paths through the notation entry
to both main theorem targets. The live ABPTV topic contains 32 entries:
seven proved, three formalized, and 22 staged.

The three changed mathematical pages were also checked in the in-app
browser. The Hermitian-form, covering-subgroup, and parent notation pages
rendered 19, 24, and 45 formulas respectively, with zero KaTeX error elements
and zero browser console errors on each page. This is a browser check of
the changed mathematical pages, not a claim of a browser run on all 284 pages.
The existing local preview was refreshed without deleting its directory.

No commit or GitHub push is part of this work.
