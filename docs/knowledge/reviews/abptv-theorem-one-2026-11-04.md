# Theorem I: root homomorphisms and the original coroot identity

Date: 2026-11-04.

Target: `unitary_shimura.algebraic_root_homomorphisms`.

## Statement and hypotheses

The mathematical statement, beginning with the original connected split reductive
real algebraic group and ending with uniqueness of the covering lift, is unchanged.
Its SHA256 digest with LF line endings is `b225bb77dfd39b7480ca4cb6b7b29eb55228fb294b952d0a032a09e2a1942e97`.
The original algebraic root, maximal torus, coroot, real-point characters, subgroup
inclusion, and compatible Lie group structures are retained. The real points need
not be connected. The group is not restricted to a semisimple group.

The geometric hypotheses in the formal statement describe the original affine,
smooth, geometrically connected real algebraic group, its original split geometric
maximal torus, and its algebraic Cartan involution. These are properties of the
connected split reductive setting of the statement. The compact complex real form
is the existing algebraic definition of the Cartan involution. The equality with
the Borel intersection is the equality assumed in the statement.

The algebraic root is a nonzero weight of the original adjoint action. The original
algebraic coroot is characterized by its pairing and original root reflection in
the original torus. No cocharacter constructed solely from a chosen differential
is substituted for that coroot.

## Formal conclusions and dependencies

`exists_normalized_algebraicRootHom` uses A1.1 to obtain the actual Cartan, root,
central-radical condition, and differentiated Cartan involution. The ambient
normalization theorem produces a nonzero Lie homomorphism. A1.2 identifies its
diagonal value with the differential of the original algebraic coroot. Equality
of the restricted weights identifies the coroots in the two results. The resulting
root-space equation uses the actual differential of the torus inclusion. The
real-valued derivative of the character agrees with its derivative into the real
units under their usual tangent identification.

`exists_algebraicRootIntegration_and_unique_lift` applies to every prescribed Lie
homomorphism with the stated diagonal differential. The unique smooth integration
is constructed before quantifying over any covering groups. Its uniqueness holds
among all smooth homomorphisms with that differential. The diagonal identity
holds for every nonzero real parameter, including the negative component. The
covering assertion quantifies over every prescribed connected smooth source
double cover and every smooth central target double cover.

`existsUnique_smooth_connectedRankOneCoverLift`, belonging to
`unitary_shimura.rank_one_cover_factorization`, proves that last assertion. The
constructed source cover maps bijectively to the prescribed connected cover:
the lifted rotations at two pi identify their nonidentity kernel elements.
Local inverses prove smoothness of the inverse. Covering uniqueness gives
uniqueness of the resulting lift. The stated groups and atlases are retained.

Theorem I uses A1.1, A1.2, ambient normalization, affine integration, the
all-parameter coroot comparison, and smooth covering lift. A1.3 and Theorem II
are not prerequisites. Theorem II continues to be proved independently for
its supplied normalized homomorphisms.

## Verification

The complete `AlgebraicRootHomomorphisms.lean` file passed Lean verification.
The build against the current dependency sources also passed all 9,055 jobs.
The source SHA256 digest is
`ad9e0bf403ea55f9282a18825af630c33692b60c82037c0e4c51b936ba17fc37`.
The written statement and both formal theorem signatures were compared with
the saved originals and are unchanged.

The axiom reports from the current shared build for both Theorem I declarations and
`existsUnique_smooth_connectedRankOneCoverLift` contain only `propext`,
`Classical.choice`, and `Quot.sound`. There is no `sorryAx` or custom axiom.
The covering-lift file has also passed its separate Lean check.

Theorem I and the explanatory root-rotation topic passed their admission
checks. The knowledge check reports zero errors and 24 warnings. The reverse
reference check reports 921 agreeing references and zero cross-mismatches,
with 74 Markdown-only and three Lean-only references. The 16 existing design
findings are outside the new proof files.

The refreshed publication contains 382 entries. Its status badges, individual
records, graph statuses, and direct dependencies agree with the current
mathematical entries. The final whole-project `lake build` passed all 9,166 jobs.
The first attempt encountered two library-file read failures; both modules passed
on retry. The combined imports then exposed a declaration-name collision in
concurrent work. The owning chat supplied distinct names, after which the final
whole-project build completed successfully. The final source hashes agree with
the saved proof, and a final comparison of all 382 published entries found no
status or dependency mismatch.

The final build, current axiom reports, publication comparison, and source copies
are saved under `../tmp/theorem-I-checkpoint-20261104/final/` relative to the
project root. The complete build record is `../tmp/theorem-I-full-build-final.log`.

## Concurrent changes

The concurrent chat "Formalize A1.1" resumed after its model-capacity error
and completed the original-geometric coroot comparison. Its final verified
`AlgebraicCartanCoroot.lean` is retained. An intermediate attempt in this task
is preserved separately and is not substituted for the concurrent result.
The new Theorem I and covering-lift files are separate. Unrelated Section 4
and Section 5 work is preserved. No broad revert, commit, or push is performed.

## Root-rotation overview

The entry `unitary_shimura.root_rotation_structure` is a topic rather than an
additional theorem. Its four linked results cover the six former assertions.
With Theorem I proved, its explanatory content is accepted and its proof field
is not applicable. Its proper status is `admitted`; each mathematical result
retains its own `proved` status and its stated hypotheses.
