# Root-rotation formalization: verification of 2026-11-01

Six constituent theorems have complete Lean proofs. The definition of
metaplecticity for the specified rank-one map is formalized. The full
root-rotation theorem remains staged, with its complete original scope
and no partial Lean witness.

| Entry | Principal declarations | Status |
|---|---:|---|
| `unitary_shimura.one_parameter_subgroups` | 4 | proved |
| `unitary_shimura.semisimple_root_normalization` | 10 | proved |
| `unitary_shimura.normalized_root_rotation_existence` | 3 | proved |
| `unitary_shimura.rank_one_cover_factorization` | 11 | proved |
| `unitary_shimura.rank_one_cover_endpoint` | 4 | proved |
| `unitary_shimura.periodic_compact_spectrum` | 3 | proved |
| `unitary_shimura.metaplectic_roots` | 1 | formalized |

The six modules are `SmoothOneParameterSubgroups`,
`SemisimpleRootNormalization`, `NormalizedRootRotationExistence`,
`RankOneCoverFactorization`, `RankOneCoverEndpoint`, and
`PeriodicCompactSpectrum`, under
`lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/`.

## Mathematical scope

The one-parameter subgroup is constructed from the actual left-invariant
vector field, using local integral-curve existence, a common local time
interval supplied by left translation, and global extension. Its group law,
full smoothness in actual charts, and uniqueness are proved. A smooth
homomorphism with discrete kernel consequently has injective actual
differential; the finite-kernel case follows in a Hausdorff source.

For a finite-dimensional real Lie algebra with nondegenerate Killing form,
a splitting Cartan, and a Cartan involution negating that Cartan, the root
homomorphism is constructed by rescaling an existing root triple. The
canonical-coroot and sign comparisons hold on the abstract Lie algebra,
as well as on the actual tangent Lie algebra. The actual-group existence
statement explicitly requires the equality between the image of the
actual compact differential and the fixed Lie subalgebra. It does not
prove that structural equality or the extension to arbitrary reductive
Lie algebras with nonzero center.

For a given normalized homomorphism, the actual differential-range clause
and the finite kernel of the actual compact map give existence of a unique
normalized compact rotation. No curve is supplied in this proof.

The additional checked application composes these two existence results
for Ma's original cover. For every actual root it proves existence of a
normalized root homomorphism and of a unique normalized compact rotation
for the literal map `C.proj.comp (C.preimage K).subtype`. Its finite kernel
is proved by the existing `preimage_proj_comp_ker_finite`; it is not an
arbitrary additional hypothesis. The stated semisimple Cartan and global
differential-range hypotheses remain explicit. Neither a homomorphism,
a curve, nor `IsNormalizedRootFamily` is assumed. The external check is
`tmp/CheckActualCoverRootRotationIntegration.lean`, with completed output
in `tmp/abptv-actual-cover-root-rotation-integration.log`.

Metaplecticity is literal absence of a smooth factor through the existing
matrix special linear group. The kernel and square descriptions are proved
consequences under the stated actual commuting diagram and smooth-descent
hypotheses. Smooth descent uses actual local inverses under
`IsLocalDiffeomorph`, which is not silently inferred from the current
smooth-cover predicate. Covering-lift uniqueness identifies the original
curves and prescribed endpoints; a further theorem obtains the projected
curve equality from matching actual derivatives at zero. Endpoint
membership and the source period remain explicit hypotheses of these
comparison theorems.

For an actual positive period $`T`$, the spectral theorem proves that every
eigenvalue of the actual imaginary representation differential is
$`2\pi n/T`$ for some $`n\in\mathbb Z`$. The proof differentiates actual
orbit maps and proves the required exponential identity. The periods
$`2\pi`$ and $`4\pi`$ give integral and half-integral eigenvalues respectively.
The theorem does not construct those root-rotation periods or assert an
odd numerator for a genuine representation.

## Proof and admission checks

All six source modules compile separately, and the complete
`RealCoveringGroups.lean` umbrella compiles with the new imports.
The combined imported axiom check succeeds for all thirty-six principal
declarations. Every axiom set is a subset of `propext`, `Classical.choice`,
and `Quot.sound`. No proof placeholder or additional axiom occurs. The
actual-cover application also has exactly these standard axioms.
No complete-library `lake build` is claimed.

The final records outside the repository are
`tmp/abptv-root-rotation-all36-axioms.log`,
`tmp/abptv-root-rotation-umbrella.log`, and the actual-cover record above.
An anonymous local-instance name conflict discovered by the combined
application was corrected with distinct explicit names; the dependent
modules were rebuilt before the successful combined checks.

Independent statement, proof, and alignment reviews cover all seven
entries and pass the five semantic gates. The referee decision is
`abptv-root-rotation-admission-referee-2026-11-01.md`. Admission checks
were completed in dependency order. Initial deferred checks for staged
prerequisites were repeated after those prerequisites were admitted;
all final checks pass. The entries are under the canonical dotted topic
directory in `nodes/`.

The final knowledge check reports zero errors and 22 baseline warnings:
21 inherited placeholders outside these new results and the uncommitted
working-tree notice. Reverse linking reports 402 matches, 69 inherited
Markdown-only references, zero Lean-only references, and zero mismatches.
Design lint retains its 15 inherited findings outside the new modules,
with no new finding. These records are
`tmp/abptv-root-rotation-final-kb.log`,
`tmp/abptv-root-rotation-final-reverse.log`, and
`tmp/abptv-root-rotation-final-lint.log`.

## Remaining full theorem

The entry `unitary_shimura.root_rotation_structure` remains staged.
The remaining assertions include integration to the actual rank-one
groups, construction and periods of the nontrivial rank-one cover, the
algebraic-coroot comparison and membership of the prescribed endpoint in
$`\widetilde M`$, and the structural comparisons needed in the general
reductive setting. The proved constituent hypotheses do not replace those
assertions in the full theorem.

No commit or GitHub push has been performed.

## Local blueprint verification

The fresh preview is `tmp/site-abptv-root-rotations-20261101`. The complete
static check passes for all 322 node payloads and pages and all 687 HTML
pages. It checks 254924 local links, 471 Lean declaration links, 101 module
links, and 13146 TeX spans, with zero issues, zero broken local links, and
no exemptions. Each of the seven entries has exactly its declared Lean
witnesses, resolved without placeholders. The full theorem remains staged
and has no partial witness. The dependency graph is acyclic. The record is
`tmp/abptv-root-rotation-preview-static.log`.

The topic has sixty mathematical entries: seventeen proved, fifteen
formalized, and twenty-eight staged. The catalogue lists the new results
and links the full remaining theorem. After verification, 1029 generated
files were copied into the existing served preview directory without
deleting it. The preview enhancements were refreshed.

The previous preview server ceased returning responses during the browser
check. Its exact preview process was identified and restarted with hidden
window and redirected output. The restored server returns HTTP 200 on the
new theorem page and remains on port 8765.

Browser checks of the seven newly admitted mathematical pages show six
proved statuses and one formalized status. Their 163 rendered formulas
have zero KaTeX errors; no console error was observed. The live graph
renders sixty-six vertices. Selecting the full root-rotation theorem
displays its staged status, all ten declared prerequisites, the proved
constituent descriptions, and the remaining assertions, without a KaTeX
or console error. These are checks of the changed pages and graph, not
an all-page browser claim. Python Playwright is not installed; the
complete all-page check is static.

The published graph has a dependency path from each of the seven
constituents through the full root-rotation goal to both
`unitary_shimura.classical_injection` and
`unitary_shimura.theta_unitarity_equivalence`. These paths were checked
on the generated graph, rather than inferred from catalogue order.
