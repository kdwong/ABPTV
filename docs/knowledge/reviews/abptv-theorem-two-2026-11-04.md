# Theorem II: compact root rotations and sign uniqueness

Date: 2026-11-04.

Target: `unitary_shimura.compact_root_rotation_construction`.

## Statement and hypotheses

The complete statement, from the initial hypotheses on the original algebraic
group through the endpoint sign alternative, is unchanged. Its SHA256 digest,
with line endings normalized to LF, is
`233df3905ccd09417dfeb382fd5f740dca68ae128f77313ce88875829c658495`.

In particular, the normalized nonzero Lie homomorphism, its smooth integration,
its smooth covering lift, and the identity with the differential of the original
algebraic coroot remain hypotheses. No subgroup Lie structure, compact rotation,
endpoint membership, period, or sign alternative has been added as a hypothesis.
The real points need not be connected, and the algebraic group has not been
restricted to a semisimple group.

The formal theorem applies to an affine smooth geometrically connected real
algebraic group with its original split geometric maximal torus and algebraic
Cartan involution. These are properties of the group and torus in the stated
connected split reductive setting. The compactness condition on the complex
points is the existing algebraic definition of the Cartan involution. The
real-point Lie structure is the established compatible structure. The subgroup
equality is precisely the assumed equality with the Borel intersection.

The formal theorem permits any original algebraic cocharacter whose differential
is the specified diagonal generator. Substituting the original algebraic coroot
therefore gives exactly the endpoint assertion of Theorem II. This more general
cocharacter assertion requires no identification of a newly constructed coroot.

## Formal conclusions

The principal declaration is
`Langlands.RealCoveringGroups.compact_root_rotation_construction` in
`LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRootRotationConstruction`.
Its conclusions include all of the following:

- Compactness and embedded Lie structures on the original fixed subgroup and its
  original covering preimage, smooth inclusions with injective differentials, and
  the restricted smooth double covering.
- Membership of both compact generators in the ranges of the actual subgroup
  differentials, together with existence and uniqueness of the lifted generator.
- Existence and uniqueness of the normalized smooth one-parameter subgroup in the
  original compact covering subgroup.
- The ambient exponential identity, equality with the supplied lifted rank-one
  rotation, and equality of its projection with the supplied rank-one rotation.
- Membership of the prescribed endpoint in the original covering Cartan
  intersection, and its equality after projection with the original algebraic
  coroot evaluated at minus one.
- For every other nonzero homomorphism with the same three normalizations,
  existence and uniqueness of its compact rotation, the simultaneous alternatives
  for the generator and the whole curve, and the corresponding endpoint inversion.

The auxiliary declaration
`Langlands.RealCoveringGroups.algebraic_root_generator_eq_or_eq_neg` obtains
the sign comparison for the original algebraic root from Comparison A1.1 and the
ambient Cartan normalization theorem. The root-space equation uses the actual
torus inclusion and the actual differential of its original algebraic character.

## Dependencies and mathematical proof

Comparison A1.3 constructs the compact subgroup Lie structures. The differential
of the involution fixes the normalized compact generator, so the fixed-subgroup
differential theorem and one-parameter existence and uniqueness give the compact
rotation. Naturality of the exponential and the comparison with the supplied
rank-one homomorphisms give the ambient identities. The assumed diagonal
differential identity gives the original coroot endpoint by the proved
cocharacter comparison. Comparison A1.1 supplies the original Cartan and roots
for the sign comparison; one-parameter uniqueness gives the curve alternative.

Theorem I is removed from the dependencies. Its construction is required when
one wishes to produce the homomorphisms for each original root, whereas those
homomorphisms and their differential identities are already supplied in Theorem
II. The fixed-subgroup rotation theorem is also removed as an unused dependency.
The exponential theorem and the rotation-comparison declarations accompanying III
are recorded as direct dependencies. No period assertion is used.

## Verification and review

The complete new module has passed an individual Lean check. Both linked
declarations were checked with `#print axioms`; each depends only on `propext`,
`Classical.choice`, and `Quot.sound`. Neither declaration depends on `sorryAx` or
a custom axiom. The checked source was compared with the final module and is
identical. The module is imported by the existing RealCoveringGroups topic module.

The schema, generality, verification, review, and acyclic-dependency admission
checks all passed before the node was moved to its numbered section under
`nodes/`. The knowledge check reports zero errors and twenty-four unrelated
warnings. The reverse-link check reports 843 agreeing references, 74 Markdown-only
references, nine Lean-only references, and zero cross-mismatches. All nine direct
dependencies are admitted, and Theorem I occurs in none of the 111 transitive
dependencies. All six catalogue links resolve to the admitted theorem.

The new module and its topic module passed their project builds. The first
complete project check encountered a temporarily unavailable compiled prerequisite
while another active check rebuilt that prerequisite. The repeated complete
project check reported errors in the concurrently edited
`CorootReflectionRealPoints.lean` and `PseudosphericalWeylInvariance.lean`.
Consequently, the complete project build is not recorded as passing. The former
prerequisite was subsequently compiled successfully by its active proof task.
These wider changes were preserved.

After the coroot and endpoint prerequisites became available, the complete proof
was checked again. To prevent concurrent regeneration from removing its inputs,
this check used a fixed copy of the 108 compiled project prerequisites and the
unchanged complete theorem source. It returned exit status zero. Both declarations
again have exactly the three standard axioms listed above. The prerequisite
checksums are retained in
`../../tmp/theorem-II-verified-prerequisites/manifest.json`, relative to the Lean
directory; the final check is recorded in
`../../tmp/theorem-II-current-full-verification.log`.

The local preview was regenerated with the existing numbered-section navigation.
The theorem page and root-rotation catalogue passed the browser render check with
zero issues, using the installed Chrome executable. The published theorem page
records proved status and includes both formal declarations.

The design checklist was applied to this change. No new mathematical definition
is introduced: the original groups, subgroups, characters, cocharacters, roots,
and differential constructions are reused. The two declarations belong to the
existing theorem node and topic, and their individual Blueprint references agree
with the node's declarations. The design linter reports sixteen findings
elsewhere in the project and none in the new module. These unrelated findings
are retained. The statement and its formal proof were reviewed together in this
session; no independent review is asserted.
