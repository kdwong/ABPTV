# Further root-rotation formalization: verification of 2026-11-01

Five further theorem entries have complete Lean proofs, and two further
definition entries are formalized. These entries comprise eighty-one
principal declarations in eight modules. The full root-rotation theorem
retains its entire statement, remains staged, and has no partial Lean
witness.

| Entry | Principal declarations | Status |
|---|---:|---|
| `unitary_shimura.normalized_root_rotation_sign` | 5 | proved |
| `unitary_shimura.lie_group_exponential` | 8 | formalized |
| `unitary_shimura.rank_one_rotation_lift` | 15 | proved |
| `unitary_shimura.sl2_iwasawa_coordinates` | 24 | proved |
| `unitary_shimura.connected_rank_one_rotation_period` | 4 | proved |
| `unitary_shimura.integrated_root_rotation_periods` | 12 | proved |
| `unitary_shimura.sl2_lie_group` | 13 | formalized |

The source modules are `NormalizedRootRotationSign`, `LieGroupExponential`,
`RankOneRotationLift`, `Sl2IwasawaCoordinates`,
`ConnectedRankOneRotationPeriod`, `IntegratedRootRotationPeriods`,
`MetaplecticRootRotationPeriods`, and `Sl2LieGroup`, under
`lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/`.

## Mathematical conclusions

Sign comparison concerns the whole actual compact one-parameter subgroup,
with every semisimple Cartan restriction retained. The exponential is
constructed from the already proved unique actual smooth one-parameter
subgroup. Its endpoint comparison concerns the original covering-group
element. Joint smoothness of the exponential as a function of all tangent
vectors is not asserted.

The literal source rotation is the cosine-sine matrix in Ma's existing
real special linear group. Its identity-based lift through a given actual
topological double cover is constructed by covering-space theory. Its
four-pi period is proved. Under connectedness of the total group, its
two-pi value is the nontrivial kernel element. The latter proof descends
an assumed trivial two-pi lift to the circle, uses the actual Iwasawa
decomposition to construct a continuous section, and contradicts
connectedness of the total double cover. No source period or monodromy
assertion is supplied as a hypothesis.

The Iwasawa decomposition and smooth structure use the original matrix
carrier and its original topology. The smooth structure is constructed
from an explicit homeomorphism onto the open set
$`(a,c,x)\in\mathbb R^3`$ with $`a^2+c^2>0`$. Matrix coefficients,
multiplication, inversion, and the literal rotation are smooth. The
ambient derivative of the rotation is the existing matrix generator.
An identification between the actual tangent Lie algebra and the
existing trace-zero matrix Lie algebra is not inferred from this fact.

Given the specified actual commuting rank-one maps and equality of the
actual projected derivatives, uniqueness identifies the prescribed
compact curve with the image of the constructed source lift. This proves
the target four-pi period, the factoring two-pi period, the endpoint
square as the kernel image, and the corresponding eigenvalue assertions
for the actual representation differential. Under the explicit local
diffeomorphism and smoothness hypotheses, literal smooth nonfactorization
gives square equal to the nontrivial central element exactly in the
metaplectic case. Endpoint membership is explicit where needed. Square
equal to one is not presented as exact order two.

The full theorem still requires existence of the connected source cover
with compatible smooth covering structure, the actual tangent-to-matrix
Lie-algebra comparison, integration of the normalized root Lie
homomorphisms, the algebraic-coroot comparison at minus one giving
endpoint membership, and the full reductive structural comparisons.

## Source attribution

The full entry contains a table of exact printed pages and equations.
The collected source is ABPTV, Section 4: equation (4.3) and its following
normalization and integration discussion, p. 710; equation (4.6), its
following sign and coroot comparison through (4.7), and the subsequent
source-rotation and order discussion, p. 711; and the spectral paragraph
preceding Remark 4.10, p. 712. The title of the full entry is descriptive,
not an invented ABPTV theorem number. General one-parameter, exponential,
coordinate, and smooth-structure results are labelled as Lie-theoretic
foundations, not separately numbered ABPTV assertions. The source's
reference [V4, Section 4.3.6] is recorded literally.

## Verification and admission

Every new source module compiles separately. The complete real-covering-
groups umbrella is checked with all eight imports. A single imported
axiom check succeeds for all eighty-one principal declarations. Every
axiom set is a subset of `propext`, `Classical.choice`, and `Quot.sound`.
No proof placeholder or additional axiom occurs. No complete-library
`lake build` is claimed. The external records are
`tmp/root-rotation-continuation-all-axioms.log` and
`tmp/root-rotation-continuation-umbrella.log`.

Independent mathematical and alignment reviews cover all seven entries.
The referee decision is
`abptv-root-rotation-continuation-admission-referee-2026-11-01.md`.
Every admission check passes in dependency order. Each successful entry
was placed in the canonical dotted topic directory before the next
dependent entry was checked. The local admission records are
`tmp/root-rotation-continuation-admission-*.json`.

The existing Mathlib and Ma objects are reused. Ma's pinned source is
unchanged. No commit or push has been performed.

The final knowledge check has zero errors and twenty-two inherited
warnings. Reverse correspondence has 483 matching declaration links,
sixty-nine inherited Markdown-only links, no Lean-only links, and no
cross-mismatch. Design lint retains fifteen inherited findings, all
outside the eight new modules. These findings have not been described
as a clean global lint result. The whitespace check passes. The audit
preserves the original groups, tangent differentials, source attribution,
permanent node identifiers, and explicit theorem hypotheses; no desired
integration map, endpoint membership, or source period is assumed in
place of the full theorem's conclusion. Existing unrelated work is
preserved.

## Local preview

The fresh static preview contains 329 mathematical entries and 694 HTML
pages. Exhaustive static checks cover all entries, all HTML pages,
257,555 local links, 552 declaration links, 109 module links, and 13,354
TeX spans, with zero issues and zero broken local links. All fourteen
dependency paths from the seven new entries through the full staged
root theorem to the two main correspondence goals are present. The
topic now contains twenty-two proved theorem entries, seventeen
formalized definition entries, and twenty-eight staged entries.

The seven new entry pages were also checked in the browser. Their
statuses are correct; all 205 rendered formulas have no KaTeX error,
and the browser reports no console error. The topic graph renders
seventy-three vertices and 193 edges. Opening the full theorem displays
its precise source table, staged status, sixteen prerequisites, and
remaining assertions. These are representative browser checks, not a
claim that every HTML page was checked in a browser. The exhaustive
static record is `tmp/abptv-root-rotation-continuation-preview-static.log`.

The refreshed preview is served by the existing local service on port
8765. The temporary verification tab was closed. No remote site was
published.
