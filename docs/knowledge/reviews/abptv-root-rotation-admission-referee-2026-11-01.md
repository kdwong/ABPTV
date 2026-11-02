---
agent: admission-referee
created_at: "2026-11-01"
decision: admit
targets:
- unitary_shimura.one_parameter_subgroups
- unitary_shimura.semisimple_root_normalization
- unitary_shimura.normalized_root_rotation_existence
- unitary_shimura.rank_one_cover_factorization
- unitary_shimura.rank_one_cover_endpoint
- unitary_shimura.periodic_compact_spectrum
- unitary_shimura.metaplectic_roots
inputs:
- abptv-one-parameter-rotation-existence-review-2026-11-01.md
- abptv-semisimple-root-normalization-review-2026-11-01.md
- abptv-rank-one-cover-factorization-endpoint-review-2026-11-01.md
- abptv-periodic-compact-spectrum-review-2026-11-01.md
---

# Referee decision on the root-rotation constituents

The six theorem entries are accepted as proved in their exact stated
scope. The supplied-map definition of metaplecticity is accepted as
formalized. The independent mathematical and alignment reviews pass all
five semantic gates. Admission proceeds in dependency order; a successful
review of a staged prerequisite does not yet place that prerequisite in
the admitted dependency graph.

The six actual Lean modules have been checked separately. The complete
real-covering-groups umbrella also compiles with all six imports. An
imported check of all thirty-six principal declarations succeeds. Every
axiom list is a subset of `propext`, `Classical.choice`, and `Quot.sound`;
no proof placeholder or additional axiom occurs. The records outside the
repository are `tmp/abptv-root-rotation-all36-axioms.log` and
`tmp/abptv-root-rotation-umbrella.log`. The earlier anonymous local-instance
name conflict was corrected by giving the new local instances distinct
explicit names and rebuilding their dependents. The final combined check
uses those corrected artifacts.

The generic one-parameter theorem constructs its curve from the actual
invariant vector field. The semisimple root theorem constructs its Lie
homomorphism from an existing root triple and Cartan positivity. The
normalized-rotation theorem constructs the unique curve from the actual
differential-range condition. None assumes the desired normalized root
family. The abstract coroot and sign comparisons are public declarations
covering the full abstract scope of their entry.

Metaplecticity is the literal failure of smooth factorization through the
existing matrix special linear group. The kernel and square criteria are
consequences, under their explicitly stated hypotheses. Smooth descent
uses actual local inverses; it is not inferred merely from a smooth
covering projection. Endpoint comparison retains the membership required
to form the prescribed element. The alternative comparison deduces equality
of projected curves from equality of their actual derivatives at zero.
The spectral theorem concerns the existing actual representation
differential and derives the exponential identity in its proof.

The full entry `unitary_shimura.root_rotation_structure` remains staged
and receives no partial Lean witness. Its unresolved assertions include
rank-one group integration, construction and periods of the nontrivial
rank-one cover, the algebraic-coroot comparison giving endpoint membership,
and the structural comparisons required in the general reductive setting.
The global compact fixed-space comparison is an explicit hypothesis of
the semisimple application, not a theorem established by these entries.

The decision concerns the listed constituents only. Their admission does
not certify the full root-rotation theorem.

The additional actual-cover application also compiles. For every actual
root it constructs a homomorphism satisfying `IsNormalizedRootHom` and
proves existence of a unique curve satisfying `IsNormalizedRootRotation`,
for the literal compact map `C.proj.comp (C.preimage K).subtype`.
Its finite-kernel hypothesis is discharged by the existing theorem
`preimage_proj_comp_ker_finite`. No homomorphism, curve, or normalized root
family is assumed. The original semisimple Cartan and global fixed-space
comparison hypotheses remain explicit. This proof uses the same three
standard axioms. The source and completed record outside the repository
are `tmp/CheckActualCoverRootRotationIntegration.lean` and
`tmp/abptv-actual-cover-root-rotation-integration.log`.
