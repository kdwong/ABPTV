# Unique rank-one integration into a linear Lie group

## Literal scope

For a finite-dimensional Hausdorff real Lie group G with a boundaryless
model and a given faithful smooth representation in the actual units
of the complex continuous endomorphisms of a finite-dimensional complex
normed space V, every real Lie algebra homomorphism from the original
matrix sl2 has a unique smooth integration on Ma's original real SL2,
with its full actual differential. Completeness of V is derived from
finite dimensionality. No irreducibility, spectral condition, period,
or integrating group homomorphism is an assumption.

The normalized-root corollary retains the actual derived ideal of the
original tangent Lie algebra, its central-radical and ideal-complement
hypotheses, a splitting derived Cartan, and the actual Cartan differential
with the stated positivity and negation properties. It constructs both
the nonzero normalized Lie homomorphism and its unique smooth integration
on the original real SL2. Its coroot is the canonical Lie-algebra coroot;
comparison with the algebraic cocharacter is not asserted.

## Proof and reused objects

The original universal-cover rotation is smooth for the already existing
covering atlas. Differentiating its actual projection identifies its
generator with the existing real matrix J. The differential of the given
representation is the actual group differential. The already existing
finite-dimensional algebra equivalence between endomorphisms and continuous
endomorphisms, with real scalar restriction, preserves the commutator.

The units tangent comparison is reused from
[`LieGroups.LinearLieAlgebra`](https://github.com/ramlaf/lean-LieGroups/blob/a8a082a47a0be44919942743a941c6b46bd07649/LieGroups/LinearLieAlgebra.lean).
It identifies the actual tangent Lie bracket of the actual units atlas
with the commutator and proves that its preferred tangent identification
is the actual differential of Units.val. Its sole compatibility change
names the local smoothness instance. Original authorship and license are
retained, and the adaptation and source hashes are recorded. The external
package now contains 98 modules: 50 LieGroups, 29 DifferentialGeometry,
and the 19 previously checked TauCeti rank-one modules.

For a differentiable one-parameter subgroup f of a complete normed real
algebra with derivative D at zero, differentiation of the group law
gives f'(t)=f(t)D. The derivative of f(t)exp(-tD) vanishes, so this product
is identically one and f(t)=exp(tD). This proves the exponential
comparison for the actual represented universal rotation. The previously
proved sl2 endomorphism theorem gives its two-pi identity. Faithfulness
detects the two-pi identity in G. The existing covering descent theorem
then supplies the smooth map on real SL2 and its full differential.
Uniqueness follows on the actual universal cover and from the
surjectivity of its projection. The derived-Cartan corollary applies
this result to the already constructed normalized homomorphism.

ABPTV uses this standard Lie-theoretic integration step in the paragraph
following equation (4.3), p. 710. It is not a separately numbered theorem
in ABPTV. The root-rotation node records this provenance and keeps the
remaining algebraic coroot and original-group comparisons explicit.

## Verification

The general integration theorem and its complete proof first compiled in
the compatibility directory; its full type and standard axioms were
inspected there. The actual project module LinearRankOneIntegration.lean
then compiled successfully, without diagnostics, in 361 lines. The actual
ReductiveRootIntegration.lean, including the new normalized-root
corollary, also compiled successfully without diagnostics.

All twelve new declarations and the external units Lie equivalence were
inspected with `#print axioms`; only `propext`, `Classical.choice`, and
`Quot.sound` occur. The full types of the integration theorem and its
normalized-root corollary were inspected. The topic umbrella compiled
successfully. The knowledge check reports zero errors and 21 inherited
warnings. Reverse references report 633 matched declarations, 69
written-only entries, no Lean-only entries, and no mismatches. Design
lint reports the same 15 existing findings elsewhere, with none in the
new modules. A fresh publication contains 336 node pages and 701 HTML
pages, with 702 Lean links and 130 module links. Static verification
found no issues or broken local links. All 32 checked paths from the
proved constituents through the full staged theorem to both principal
targets are present. No full Langlands build is claimed. No commit or
push has been made.

## Remaining original-group obligations

A faithful smooth representation of the original algebraic real-point
group has not been constructed by this theorem. The algebraic coroot
identity and the comparisons establishing the stated derived-Cartan
hypotheses from the original split reductive algebraic group remain
unproved. The full root-rotation theorem is staged and has no partial
Lean witness. TauCeti's algebraic embedding theorem and automatic
smoothness theorem are being checked separately as possible sources
for the representation construction; neither is yet imported by this
project application.
