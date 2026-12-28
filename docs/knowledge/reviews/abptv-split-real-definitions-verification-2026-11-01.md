---
agent: admission-referee
created_at: "2026-11-01"
decision: admit
targets:
  - tori.split_torus_scheme
  - reductive_groups.split_maximal_torus_definition
  - affine_group_schemes.real_points_closed_immersion
  - unitary_shimura.lie_group_differential
  - unitary_shimura.central_double_cover_definition
  - unitary_shimura.hermitian_harish_chandra_modules
  - unitary_shimura.split_real_group_definition
---

# Split real groups, central covers, and Hermitian modules: definition continuation

The three principal definition files are:

- `SplitRealGroup.lean`: the split simply connected almost-simple real
  algebraic-group condition on the original real group scheme.
- `CentralDoubleCover.lean`: topological and smooth central double-cover
  conditions on Ma's existing extension, with actual subgroup restrictions.
- `HermitianHarishChandraModules.lean`: nondegenerate Hermitian and
  unitarizable conditions on the full existing Harish-Chandra module.

The accompanying split-torus, geometric-maximality, real-point immersion,
and actual differential comparisons supply seven newly admitted
constituents. The broad `unitary_shimura.notation` entry remains staged:
the definitions above do not supply a canonical real-point analytic atlas
or every additional subgroup and root-system comparison in that entry.

## Mathematical definitions and comparisons

The split-torus definition is an actual isomorphism of group schemes to
the existing `splitTorusOver` of a finite free integer lattice, quantified
as an existing bundled finitely generated module. Its original group law
is retained. The completed coordinate comparison proves that the existing
split-torus-algebra predicate gives such an isomorphism of the existing
Hopf-spectrum group schemes. It uses the canonical evaluation bialgebra
isomorphism and its convolution-compatible maps on points, without using
the inherited torus proof placeholders. The converse is not asserted.

Geometric maximality is maximality among all closed torus subobjects after
the actual extension to a specified algebraic closure, including subgroups
which do not descend to the ground field. The canonical representative
comparison `baseChangeSubgroupIso` reuses `Subobject.underlyingIso` and the
previous preservation proof. Splitness of the actual ABPTV real algebraic
group is joined to geometric almost-simplicity and algebraic simple
connectedness on the same scheme with the same group law.

Closed real subgroup points are closed for the existing regular-function
topology. More generally, an actual real closed immersion into an affine
group scheme gives a closed embedding of point sets, and its image is the
common zero locus of the kernel of pullback on global functions. Source
affineness is deduced; finite type and preservation of multiplication are
not required for the topological assertion.

For an actual smooth group automorphism with smooth inverse, the actual
derivative at the identity preserves the tangent Lie bracket and gives a
Lie algebra equivalence. The existing group and Lie Cartan conditions are
then compared. Group involutivity is retained explicitly for possibly
disconnected groups. The result does not claim differential functoriality
for every general smooth homomorphism.

Central-cover definitions retain Ma's exact extension and distinguished
kernel element. The subgroup restriction is another value of Ma's existing
structure with the actual restricted projection. Its genuine predicate is
literally the original epsilon action. The smooth-cover predicate concerns
supplied finite-dimensional real Lie groups and their actual smooth
projection; no local-diffeomorphism or differential-isomorphism theorem is
claimed here. Connectedness and the particular nontrivial ABPTV cover are
additional conditions of the relevant later statements.

The Hermitian-module definition retains every smooth local-finiteness,
admissibility, actual differential, covariance, and enveloping-generation
condition from the existing Harish-Chandra predicate. The underlying real
Lie action is the existing inclusion into the complexified tangent Lie
algebra. Nondegeneracy uses Mathlib's existing sesquilinear-form predicate.
The unitarizable condition is equivalent to existence of such a Hermitian
module form which is strictly positive on every nonzero diagonal; this
positivity itself proves nondegeneracy. No unitary globalization is asserted.

## Independent review and admission

The review reports are:

- [Split tori, maximality, and the real algebraic group](abptv-split-tori-review-2026-11-01.md).
- [Closed immersions on real points](abptv-real-points-closed-immersion-review-2026-11-01.md).
- [The actual Lie-group differential](abptv-lie-group-differential-review-2026-11-01.md).
- [Central covers and Hermitian modules](abptv-cover-hermitian-definitions-review-2026-11-01.md).

All five semantic gates pass, with the reference gate waived where permitted
for the self-contained constituents. The mathematical statements, proofs,
generality, and correspondence to the listed Lean declarations are accepted.
The seven deterministic admission checks passed in dependency order.
The referee admits the five definition entries as formalized and the two
theorem entries as proved. The additional subgroup representative comparison
belongs to its existing formalized node.

## Focused verification

All seven new modules and the extended subgroup module compile without
warnings under the prescribed Lean 4.33 toolchain. The four changed topic
umbrellas also compile. The combined declaration check covers 43 new or
extended public declarations: 42 in the new modules and the one canonical
subgroup comparison. All print only `propext`, `Classical.choice`, and
`Quot.sound`; none depends on a proof placeholder or a custom axiom.
The complete output is outside the repository at
`tmp/abptv-split-real-definitions-axioms.log`.

Design lint reports the same 15 inherited findings and none in the new
sources. No full-library build is claimed for this ordinary continuation.

The combined interface check imports the four topic umbrellas together.
It uses the original real-point carrier, its constructed topology, Ma's
actual inverse-image subgroup and projection, the original genuine
predicate, and the new Hermitian and unitarizable predicates. Supplied
smooth structures are explicit hypotheses on those same carriers; the
check asserts no construction of them. This check passed without errors
or warnings. Its source and output are
`tmp/CheckSplitRealDefinitionsIntegration.lean` and
`tmp/abptv-split-real-definitions-integration.log`.

Eight bounded alignment reports, including the extended subgroup comparison,
were validated. The knowledge check reports zero errors and the same 22
inherited warnings. The reverse-reference check reports 264 matched links,
69 inherited Markdown-only links, no Lean-only links, and no mismatches.

## Blueprint verification

All 301 mathematical pages and their payloads passed the static checks,
including every visible status badge. The 333 declaration references and
82 module references have resolved source-URL fields; no emphasis damage
was found in 12,758 TeX spans. No new broken local links were found. The
two inherited numeric citation links recorded in the preceding continuation
remain unchanged.

The ABPTV catalogue contains 40 mathematical entries: nine proved, nine
formalized, and 22 staged. All seven new entries have directed dependency
paths through the notation entry to both principal targets. The fourteen
concrete paths are recorded in `tmp/abptv-split-real-preview-static.log`.

The seven new pages, the revised combined notation page, and the extended
subgroup page were also inspected in the in-app browser. They rendered
25, 24, 21, 20, 20, 16, 7, 59, and 29 formulas respectively, with no KaTeX
errors or browser console errors. The actual catalogue displayed the
40-entry counts. The graph rendered all 46 expected vertices, including
the new real algebraic-group definition and its edge into the notation
entry. This total includes the topic vertex and five external-topic
vertices. The checked preview was copied into the served directory without
deletion, and the temporary verification tab was closed. These are actual
browser checks of the changed pages and graph; the all-page check above
is static.

## Remaining comparisons for the combined notation entry

The main remaining analytic construction is a compatible canonical smooth
manifold and Lie-group structure on the actual point set
$`\mathbf G(\mathbb R)`$ with its regular-function topology. The pinned
sources already contain algebraic smooth presentations, analytic
multivariable-polynomial evaluation, and analytic implicit-function charts.
They do not yet compare the algebraic presentation Jacobian with the actual
analytic derivative on this point set or construct the required compatible
charts. No independently supplied manifold is substituted for this theorem.

The algebraic-to-tangent Lie-algebra comparison, the associated semisimplicity
and root identifications, maximal compactness, the specified Borel and
unipotent radical, and the selected nontrivial covering group retain their
separate existence or comparison obligations. The full notation entry has
no partial Lean witness claiming these have been constructed.

No source has been committed or pushed.
