# Verification of the pseudospherical and petite type definitions

Date: 2026-11-01. All changes remain local and uncommitted on
`codex/abptv-blueprint`; no commit or push was performed. Temporary paths
below refer to `C:/Users/kayue/Desktop/ABPTV/tmp`, outside the repository.

## Definitions and proved comparisons

ABPTV Definition 4.9(1)--(3) is formalized on specified compatible
structures and normalized root families. It does not require genuineness
of a pseudospherical type. The full reductive scope is retained: the
definition imposes no nondegeneracy of the Killing form on the whole
ambient Lie algebra.

The family condition retains the actual fixed subgroup, Borel
intersection, Cartan inclusion differential, actual nonzero root indices,
true simultaneous eigenspaces, compact inverse-image group, original
covering projection, actual normalized rank-one homomorphisms, actual
compact one-parameter subgroups, and membership of their endpoints in
the actual inverse image of M. The root vector is the actual tangent
generator, and the prescribed root element is the actual curve value at
pi. No arbitrary root-indexed endomorphisms or alternative covering-fiber
lifts are substituted.

| Lean source | Public declarations |
|---|---:|
| `NormalizedRootHomomorphisms.lean` | 16 |
| `RootRotations.lean` | 10 |
| `FiniteRepresentationDifferential.lean` | 9 |
| `CompactTypeLevel.lean` | 10 |
| `RootElementSpectral.lean` | 8 |
| `PseudosphericalTypes.lean` | 10 |
| Total | 63 |

All six sources are in
`lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/`.
The actual representation differential is constructed from the existing
orbit derivative. Its complexification is the existing tensor-product
extension, with the imaginary operator evaluated at `Complex.I ⊗ Z`.
Naturality under existing representation equivalences, independent sign
invariance, and monotonicity are proved before descent to the existing
`CompactType` quotient. The bounds one half, one, and two give the
pseudospherical, fine, and petite predicates and their implications.
Occurrence in the full representation means an existing injective
intertwiner into its actual compact restriction.

The eight root-element spectral consequences require no finiteness,
irreducibility, or centrality of the element. They establish the inverse
comparison, the square-one criterion, and the genuine square-epsilon
consequences; they do not establish the geometric square hypotheses.

## Independent review and admission

The three independent review records are:

- `abptv-pseudospherical-rank-one-spectral-review-2026-11-01.md`;
- `abptv-compact-differential-level-review-2026-11-01.md`;
- `abptv-pseudospherical-definitions-review-2026-11-01.md`.

They record all five semantic gates and distinguish the conditional
definitions from the unproved geometric and analytic assertions. Six
bounded alignment reports were validated at 03:45:54--03:46:19 UTC.
Each admission dry run passed schema, generality, verification, review,
and dependency gates. The referee admitted four definition entries as
formalized and two theorem entries as proved.

## Compiler and axiom evidence

Every source and the changed RCG umbrella compile without diagnostics.
`CheckPseudosphericalDefinitions.lean` imports all six modules and checks
all 63 declarations. Its final log is
`abptv-pseudospherical-all63-axioms.log`; every axiom list is a subset of
`propext`, `Classical.choice`, and `Quot.sound`. There is no `sorryAx`.
The principal full signatures were also printed.

The short cross-module check `CheckPseudosphericalIntegration.lean`
imports the RCG umbrella and passes with exit zero and no diagnostics.
It proves that the actual covering-projection differential sends the
compact root vector to the original normalized rank-one generator, and
that the prescribed finite-subgroup element has the literal underlying
value `γ α Real.pi`. Its log is
`abptv-pseudospherical-integration.log`. No complete-library build is
claimed.

## Assertions that remain staged

The original nonfactorization definition is retained in
`unitary_shimura.metaplectic_roots` without a Lean witness. The following
five theorem goals retain the source's other assertions:

1. `unitary_shimura.root_rotation_structure`: existence, canonical
   coroot, integration, sign uniqueness, subgroup membership, actual
   exponentiation and period comparisons, and integral/half-integral
   eigenvalues.
2. `unitary_shimura.pseudospherical_weyl_invariance`: metaplectic
   root-length classification, nonmetaplectic centrality, the conditional
   spectral criterion and Weyl invariance.
3. `unitary_shimura.pseudospherical_extension`: Proposition 5.2,
   including existence, bracket and period checks, and uniqueness.
4. `unitary_shimura.pseudospherical_central_character_exceptions`:
   the two exceptional families under the connected nontrivial-cover
   hypotheses, with positive rank parameter.
5. `unitary_shimura.linear_pseudospherical_types`: the possibly
   disconnected linear-group assertions, component characters, and
   principal-series restrictions and unitarity.

Their written source discussions are not completed Lean proofs.
Formalization of Definition 4.9 does not certify these assertions. The
new prerequisite edges record actual uses of the extension, rank-one
period, Weyl/classification, and linear-character results; the global
central-character exception is retained as a separate side assertion.

## Knowledge and local preview checks

The deterministic knowledge check reports zero errors and 22 baseline
warnings (21 inherited placeholders and the uncommitted-tree notice).
Reverse linking reports 366 matches, 69 inherited Markdown-only links,
zero Lean-only links, and zero mismatches. Design lint has no new
findings; its 15 inherited findings are outside this change.

The fresh preview is `site-abptv-pseudospherical-20261101`. Its complete
static check passes for all 316 node pages and payloads and all 681 HTML
pages. It checks 252,670 local links, 435 declaration links, 94 module
links, and 12,990 TeX spans. There are no broken local links and no
exemptions; the two former numeric citations were repaired when their
source paragraphs moved to the separate goals. All 63 new declarations
resolve without placeholders. The catalogue has 54 entries: eleven
proved, fourteen formalized, and 29 staged. The six retained source
entries remain staged. All required definition-to-main and
structure-to-main paths pass, and the graph is acyclic. The central
character exception remains a separate side assertion, rather than an
invented prerequisite of the two main results. The log is
`abptv-pseudospherical-preview-static.log`.

After this check, 1,017 generated files were copied into the existing
served `tmp/site` directory without deleting it. The existing server
remains available on port 8765; its preview enhancements were refreshed.
Browser checks of all twelve changed mathematical pages find the six
intended admitted statuses and six staged statuses. They render 274
formulas in total, with zero KaTeX errors and zero console errors.
The live graph renders sixty vertices. Selecting the compact-type entry
opens its formalized definition, including Definition 4.9(3) and the
explicit normalized-root-family conditions, with no console or KaTeX
errors. The temporary verification tab was closed; the user's tabs and
the existing server were retained.

The all-page checks are static. Only those twelve mathematical pages and
the live graph were executed in the browser; no all-page browser claim
is made. `git diff --check` passes apart from ordinary line-ending
notices. No commit or push was performed.
