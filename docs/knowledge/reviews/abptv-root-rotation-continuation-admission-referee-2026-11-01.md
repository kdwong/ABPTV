---
agent: admission-referee
created_at: "2026-11-01"
decision: admit
targets:
- unitary_shimura.normalized_root_rotation_sign
- unitary_shimura.lie_group_exponential
- unitary_shimura.rank_one_rotation_lift
- unitary_shimura.sl2_iwasawa_coordinates
- unitary_shimura.connected_rank_one_rotation_period
- unitary_shimura.integrated_root_rotation_periods
- unitary_shimura.sl2_lie_group
inputs:
- abptv-normalized-root-rotation-sign-review-2026-11-01.md
- abptv-lie-group-exponential-review-2026-11-01.md
- abptv-rank-one-rotation-constructions-review-2026-11-01.md
- abptv-sl2-iwasawa-coordinates-review-2026-11-01.md
- abptv-integrated-root-rotation-periods-review-2026-11-01.md
- abptv-sl2-lie-group-review-2026-11-01.md
---

# Referee decision on the further root-rotation constituents

The five theorem entries are accepted as proved in their exact stated
scopes. The exponential and special-linear Lie-group definitions are
accepted as formalized. The independent reviews examine the complete
statements, proofs, and correspondence with their mathematical entries.
All five semantic gates pass; source verification is formally waived by
the project configuration, but the stated ABPTV passages were checked.

All eight source modules compile. A single imported check succeeds for
all eighty-one principal declarations. Every axiom set is a subset of
`propext`, `Classical.choice`, and `Quot.sound`; no proof placeholder or
additional axiom occurs. The external record is
`tmp/root-rotation-continuation-all-axioms.log`.

The source curve, its lift, its four-pi period, and its nontrivial two-pi
value in a given connected double cover are constructed and proved.
Neither a period nor a monodromy assertion is assumed. The proof uses
the actual matrix group, its original topology, and its proved Iwasawa
decomposition. The smooth structure is likewise constructed on that
original group by an explicit open chart. It does not assert an
unproved identification of tangent and trace-zero matrix Lie algebras.

The sign and exponential identities concern the existing actual tangent
generators and prescribed covering-group elements. The target period and
square conclusions use specified actual commuting rank-one maps and
matching actual derivatives. The smooth nonfactorization criteria retain
the explicit local-diffeomorphism and smoothness hypotheses. Endpoint
membership is retained where needed. None of these assertions proves
existence of the integrated rank-one maps or the algebraic-coroot
comparison at minus one. The factoring case proves a square equal to
one, rather than an unproved assertion of exact order two.

The full root-rotation entry remains staged, with its complete statement
and no partial Lean witness. Its remaining assertions are recorded there.
The ABPTV references distinguish the statements collected from pp. 710-712
from the separately proved Lie-theoretic foundations. Admission proceeds
in dependency order into the canonical dotted topic directory. No
commit or remote publication is authorized by this decision.
