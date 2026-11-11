# Verification of the ABPTV notation definitions

Date: 2026-11-01. This continuation remains local and uncommitted on
`codex/abptv-blueprint`. No commit or push is authorized by this task.
Temporary paths prefixed by `tmp/` below are relative to
`C:/Users/kayue/Desktop/ABPTV`, outside the `Langlands` repository.

## Scope of the completed definitions

The entry `unitary_shimura.notation` defines compatible choices on the
original algebraic groups, their actual real points, and their actual
subgroups. Its completed defining dependencies already supply the split
simply connected almost-simple algebraic group condition, Cartan
involutions, Ma's central double covers and genuine condition, full
Harish-Chandra modules, and invariant Hermitian forms.

This continuation supplies the remaining notation and comparisons:

| Source | Principal declarations |
|---|---:|
| `Notation.lean`: fixed subgroup, Borel intersection, compact intersection, identity component, and membership/comparison lemmas | 12 |
| `CompactTypes.lean`: actual smooth irreducible `FDRep` isomorphism classes | 3 |
| `RootParameters.lean`: actual inclusion differentials, their ranges, parameter identifications, canonical root subset and compatible positive base, Weyl action and reflection formulas | 13 |
| `AlgebraicSubgroupNotation.lean`: real-point image of the actual Borel unipotent radical and its factorization/inclusion lemmas | 3 |
| `CentralDoubleCover.lean`: connected smooth double-cover condition on Ma's original extension | 1 |
| `UnipotentRadical.lean`: actual coordinate-comodule unipotence and greatest normal subgroup condition | 7 |
| Total | 39 |

The coordinate Hopf algebra is Mathlib's canonical construction from the
original group object. The radical's normality is tested on every test
scheme, inside the specified ambient group. No independent coordinate
coalgebra, replacement representation, group scheme, root system, Weyl
group, or real-point carrier is introduced.

## The assertions that remain unproved

Formalization of a conditional definition does not construct its choices
from the original algebraic hypotheses. All of the corresponding
assertions are retained in separate staged theorem goals:

1. `unitary_shimura.real_points_lie_structure`: compatible Lie structures
   on the actual real points, connectedness, and algebraic/tangent
   comparison with nondegenerate Killing form.
2. `unitary_shimura.borel_cartan_comparison`: actual embedded subgroup
   structures, maximal compactness, split-Cartan identification, splitting
   Cartan Lie algebra, compatible positive roots, existence of the
   unipotent radical, and the compact inverse-image subgroup.
3. `unitary_shimura.connected_double_cover_existence`: existence and
   uniqueness up to isomorphism over the original group.

The parent definition explicitly supplies the compatible Lie structures,
smooth injective inclusion differentials, tangent semisimplicity and
nondegenerate Killing form, splitting Cartan hypotheses, and compatible
positive base. These are not silently inferred. The subgroup differential
identifications proved here are real linear equivalences; a general
smooth-homomorphism Lie-bracket comparison is not claimed by those
equivalences. Both principal ABPTV theorem goals depend on the separate
structure-theorem goals, so these obligations remain visible in the graph.

The three structure-theorem goals have no Lean witnesses and remain
staged. This continuation does not establish the original unconditional
construction of all notation from an algebraic group alone.

## Independent review and alignment

- `abptv-unipotent-definitions-review-2026-11-01.md` reviews unipotence,
  the radical, and the actual composite inclusion on real points.
- `abptv-subgroup-compact-types-review-2026-11-01.md` reviews the subgroup
  formulas, smooth representation isomorphism classes, and the scope of
  the three retained theorem goals.
- The complete conditional-definition review and the validated bounded
  alignment reports are recorded separately in this directory.

Admission certifies only the written conditional definitions and their
proved accompanying comparisons. It does not certify the three staged
existence and comparison results.

## Verification

All individual changed source modules and both changed topic umbrellas
compile. `tmp/CheckABPTVNotation.lean` imports the two umbrellas and prints
the axioms of exactly 39 declarations. Its final log,
`tmp/abptv-notation-all39-axioms-final.log`, contains only subsets of
`propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`.

The complete parent review is
`abptv-notation-definition-review-2026-11-01.md`. The two bounded
alignment reports were validated and written at 02:36:30 and 02:36:36 UTC.
Both admission dry runs passed schema, generality, verification, review,
and dependency gates. The referee admitted the two definition nodes as
`formalized`. The parent is now in
`nodes/RepresentationTheory.RealCoveringGroups/notation.md`, and the
unipotent definition in
`nodes/AlgebraicGroups.ReductiveGroups/unipotent_radical_definition.md`.
The three structure-theorem goals remain staged.

The final deterministic knowledge check reports zero errors and 22
warnings: 21 inherited placeholder warnings and the uncommitted-tree
warning. Reverse linking reports 303 matched links, 69 inherited
Markdown-only links, zero Lean-only links, and zero mismatches. Design
lint retains its 15 inherited findings, with no finding in the changed
definitions. `git diff --check` passes, apart from ordinary line-ending
notices. No complete-library build is claimed.

The same-carrier integration check
`tmp/CheckABPTVNotationIntegration.lean` also completes with exit zero,
zero errors, zero warnings, and no placeholders. Its final log and summary
are `tmp/abptv-notation-actual-integration-final.log` and
`tmp/abptv-notation-actual-integration-summary.json`. The source SHA256 is
`97A707E694B960D556A4A671BBAC4737C4D65A1E7DD602BD4C795263B3B78D51`.

That check uses the original regular-function topology and actual
real-point carrier, the actual Borel point image, its radical's composite
image, the computed fixed/intersected/identity-component subgroups, Ma's
actual inverse-image covers, actual inclusion differentials for both
Cartan and Borel subgroups, the compatible canonical positive base, Weyl
evaluation/reflection on actual subgroup tangent parameters, and compact
types and Harish-Chandra conditions on the actual inverse image of the
fixed subgroup. Compatible smooth structures are supplied explicitly;
no analytic atlas is thereby constructed.

The fresh local preview is
`tmp/site-abptv-notation-definitions-20261101`. The complete static check
passes for all 305 node pages and payloads and all 670 HTML pages. It
checks 248,545 local links, 372 declaration links, 88 module links, and
12,845 TeX spans, with zero required issues. The two inherited numeric
citations in `pseudospherical_types.md` remain the only known local-link
exceptions. The log is `tmp/abptv-notation-preview-static.log`.

The ABPTV topic contains 43 entries: nine proved, ten formalized, and 24
staged. The parent has all 32 declaration links resolved; the shared
unipotent node has all seven resolved. The three separate theorem goals
remain staged. All six paths from the parent through these goals to the
two main targets exist, and the graph is acyclic.

After that check, 995 generated files were copied into the existing
`tmp/site` directory without deleting it. The existing local server is
available on port 8765, and `scripts/open_blueprint.py --no-open` refreshed
its enhancements. Browser verification of the parent, the unipotent
definition, and the three theorem goals finds respectively 98, 13, 5, 23,
and seven rendered formulas, with no KaTeX or console errors. The displayed
statuses are formalized for both definitions and staged for all three
theorem goals. The live dependency graph renders 49 vertices; selecting
the notation vertex opens its formalized definition and the explicit
conditional scope. The three theorem-goal vertices are present. No graph
console or KaTeX error is present.

The 670-page check is static; only the five changed mathematical pages and
the live graph were executed in the browser. No all-page browser-execution
claim is made. The temporary verification tab was closed. The user's tab
and the existing server were retained. No commit or push was performed;
the repository HEAD remains `2e8b683b38c27d92af5d01ea4f700ac859ce4b59`.
