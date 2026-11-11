# Formalization blueprint for unitary Shimura correspondences

The blueprint follows the numbered results of ABPTV. Each entry gives the
statement, its mathematical proof or a reference for a cited calculation,
and the Lean verification of the indicated steps. A Lean reference to a
specialization or a conditional assertion retains its stated hypotheses.
The [supporting results](docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/topics.md)
include the prerequisite constructions and the formalization status of each entry.

| Section | Numbered results |
| --- | --- |
| 1 | [Introduction and principal theorems](docs/knowledge/paper/01.md) |
| 2 | [Representations of covers of abelian groups](docs/knowledge/paper/02.md) |
| 3 | [The centre of the covering Cartan](docs/knowledge/paper/03.md) |
| 4 | [Pseudospherical principal series](docs/knowledge/paper/04.md) |
| 5 | [Pseudospherical representations of nonlinear groups](docs/knowledge/paper/05.md) |
| 6 | [The associated linear group](docs/knowledge/paper/06.md) |
| 7 | [The conjectural correspondence](docs/knowledge/paper/07.md) |
| 8 | [Reduction to real infinitesimal character](docs/knowledge/paper/08.md) |
| 9 | [Petite representations of the Weyl group](docs/knowledge/paper/09.md) |
| 10 | [Action of the Weyl group](docs/knowledge/paper/10.md) |
| 11 | [Petite compact types in the simply laced case](docs/knowledge/paper/11.md) |
| 12 | [Petite compact types for classical groups](docs/knowledge/paper/12.md) |
| 13 | [Intertwining operator methods](docs/knowledge/paper/13.md) |
| 14 | [The metaplectic–orthogonal correspondence](docs/knowledge/paper/14.md) |

The principal targets are Theorems 1.4 and 1.5 of J. Adams, D. Barbasch,
A. Paul, P. Trapa, and D. A. Vogan, Jr., *Unitary Shimura correspondences
for split real groups*, J. Amer. Math. Soc. **20** (2007), 701--751,
[DOI](https://doi.org/10.1090/S0894-0347-06-00530-3).
The scope is the ABPTV part of [Task 3](https://langlandsproject.github.io/2026xmu/tasks/#real-shimura).
The Renard--Trapa papers listed in the same task constitute a separate undertaking.

## Principal statements

Fix the split real group, its connected double cover, the pseudospherical
representations, and the parameter map \(D^t=d\Psi^t\) as in the
[definitions](docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/01_introduction/notation.md)
and the [associated linear group](docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/06_associated_linear_group/associated_linear_group.md).

**Theorem A (ABPTV, Theorem 1.4).** For every classical group in the stated
setting, \(D^t\) restricts to an injection
\[
\operatorname{CS}(\widetilde\delta,\widetilde G)
\longrightarrow \operatorname{CS}(\delta^\sharp,G^\sharp).
\]
The complementary series sets consist of parameters for which the specified
distinguished irreducible representations are unitarizable. The theorem
concerns all complex parameters, not only real parameters.

**Theorem B (ABPTV, Theorem 1.5).** Let \(n\geq1\), and let \(\pi\) be
an irreducible Harish-Chandra module for \(\operatorname{Mp}(2n,\mathbb R)\)
containing the compact type \(\det^{1/2}\). Its corresponding irreducible
representation \(\theta(\pi)\) of \(\operatorname{SO}(n+1,n)\), under the
Howe correspondence with the choices specified in Section 14, is unitarizable
if and only if \(\pi\) is unitarizable.

The corresponding statements and proofs are in the
[classical-injection entry](docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/13_intertwining_operators/04_classical_injection/classical_injection.md)
and the [theta-equivalence entry](docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/14_theta_correspondence/theta_unitarity_equivalence.md).
Conjectures 1.3 and 7.1 remain explicitly
[conjectural](docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/07_conjectural_correspondence/conjectural_correspondence.md)
in this account of the paper.

## Order of the proofs

The classical argument has the following dependencies. Each arrow denotes
use of an earlier mathematical assertion, not merely an order of exposition.

```mermaid
flowchart TD
  C[Central covers and root lattices] --> G[Associated linear group and coroot scaling]
  P[Pseudospherical compact types and distinguished factors] --> M[Weyl actions on multiplicity spaces]
  M --> W[Equality of petite Weyl constituents]
  G --> R[Equality of rational Weyl operators]
  M --> I[Petite intertwining formula]
  R --> T[Transfer of petite positivity]
  I --> T
  W --> T
  H[Invariant forms and radical quotients] --> A[Classical injection for real parameters]
  T --> A
  B[Barbasch's spherical unitarity theorem] --> A
  A --> F[Classical injection for complex parameters]
  L[Levi reduction and normalized induction] --> F
```

For the metaplectic equivalence, the reverse implication additionally uses
the oscillator representation, the correspondence of compact types,
the induction principle for theta lifting, preservation of unitarity in
the stable range, the classification of low-rank unitary representations,
and the comparison of infinitesimal characters. These assertions are
listed separately in the
[theta prerequisites](docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/14_theta_correspondence/theta_auxiliary_theorems.md).
They are not consequences of the finite Weyl-group identities.

## Proposed divisions of the formalization

| Division | Mathematical content | Criterion for completion |
|---|---|---|
| I | Commutator pairing; image of the center; finite genuine central-character classification; lattice radical modulo two | Proofs for the general finite-group and lattice statements, followed by the explicit specialization to the compact Cartan cover |
| II | Rank-one Weyl operators, their eigenspaces, specified ordered products, and equality under coroot scaling | Denominators and order of composition explicit; no unproved independence of reduced expressions |
| III | Pseudospherical compact types, the distinguished irreducible factor, multiplicity spaces, and their Weyl action | Well-definedness and uniqueness proved; opposite Hom conventions compared by an explicit duality |
| IV | Petite compact types and their Weyl constituents for the classical families | Rank and parity restrictions stated for each family; the required set equality proved |
| V | Normalized intertwining operators and the invariant form on the distinguished factor | Analytic normalization and factorization proved; kernel identified with the radical; positivity transferred to the actual irreducible factor |
| VI | Spherical unitarity detection and real-parameter classical injection | The imported Barbasch theorem either proved or retained as an explicit hypothesis of a conditional theorem |
| VII | Reduction through Levi subgroups | Central imaginary parameters, trivial restricted covers, irreducibility, and unitarity of normalized induction accounted for |
| VIII | The metaplectic Howe correspondence and Theorem B | Nonvanishing, character twists, low-rank statements, stable-range theorem, and parameter comparison proved or named explicitly as hypotheses |

Division I and the abstract identities in Division II provide independent
starting points for two contributors. The latter take a specified coroot
comparison as a hypothesis; their specialization to the actual groups uses
Division III. The analytic and theta assertions should be divided into
individual results before attempting the two principal theorems.

The eight divisions are recorded as [issues 1--8](https://github.com/kdwong/ABPTV/issues),
with their prerequisite relations and completion criteria. The first two
starting tasks are [central covers and lattices](https://github.com/kdwong/ABPTV/issues/1)
and [rank-one Weyl operators](https://github.com/kdwong/ABPTV/issues/2).

The finite specialization of Proposition 2.2 is deliberately distinguished
from its broader Lie-group statement. Likewise, Theorem A supplies only one
implication; Theorem B does not establish the conjecture for every split group.

## Mathematical conventions requiring particular care

1. \(A\) is the full split Cartan; \(A^0\) is its identity component.
2. The parameter map is pullback by \(D=d\Psi\). A metaplectic coroot is
   multiplied by two. For the symplectic--odd orthogonal pair, \(D\) is
   the identity in the usual coordinates.
3. The multiplicity space is
   \(\operatorname{Hom}_{\widetilde M}(V_\mu,V_{\mu_0})\), as in ABPTV.
4. The bounds defining pseudospherical, fine, and petite compact types are
   respectively \(1/2\), \(1\), and \(2\).
5. Positive semidefiniteness is required on principal-series multiplicity
   spaces. Positive definiteness is obtained only after quotienting by the
   radical and identifying that quotient with the distinguished factor.
6. The reduction to real parameters is a separate theorem. The positivity
   argument in Section 13 alone does not prove the assertion for all
   complex parameters.
7. \(O(n+1,n)\), \(SO(n+1,n)\), and the corresponding spin group are
   related by restriction and covering maps. They are not identified by notation.

The [source-convention review](docs/knowledge/reviews/abptv-source-conventions.md)
records places where the printed formulas require particular care.

## Status and relation to the workshop requirements

The mathematical entries are under
`docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/` when admitted,
and under `docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/`
while proposed. They contain definitions, precise statements, mathematical proofs where
provided, exact source locations, and explicit dependency lists.
The commutator-pairing lemma now has a checked Lean proof and an independent
alignment review. Its complete formal statement is
`Langlands.RealCoveringGroups.commutatorPairing_spec`; see the
[verification record](docs/knowledge/reviews/abptv-commutator-pairing-verification.md).
The finite-group case of ABPTV Proposition 2.2 is also proved in
`Langlands.RealCoveringGroups.finite_central_character_spec`. It includes
existence and uniqueness for a genuine central character, the dimension-square
formula, and the induced-representation decomposition; see its
[verification record](docs/knowledge/reviews/abptv-proposition-2-2-verification.md).
The character-vanishing lemma, central-character definitions, and constituent
existence and induction results have their own linked entries. The general
Lie-group form of Proposition 2.2 remains open in the formalization. The
[current status review](docs/knowledge/reviews/abptv-project-status-2026-11-05.md)
records the totals and the scope of the Section 5 and Section 8 results.
The earlier algebraic results are independent of the broader
Lie-group notation entry; see the
[admission decision](docs/knowledge/reviews/abptv-algebraic-admission-2026-10-31.md).

The notation entry now defines compatible choices on the original groups
and actual subgroups. Its 32 accompanying declarations and the seven shared
unipotent-radical declarations complete the conditional defining content;
see the [verification record](docs/knowledge/reviews/abptv-notation-definition-verification-2026-11-01.md).
The original existence and comparison assertions remain explicit staged
goals: [real-point Lie structures](docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/01_introduction/real_points_lie_structure.md),
[Borel--Cartan comparisons](docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/01_introduction/borel_cartan_comparison.md),
and [the connected double cover](docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/01_introduction/connected_double_cover_existence.md).
Both main theorem goals depend on those assertions. The conditional
definitions do not prove them.

The [pseudospherical, fine, and petite type definitions](docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/04_pseudospherical_principal_series/02_compact_types/pseudospherical_types.md)
now use actual normalized compact root rotations and actual representation
differentials. Their isomorphism and sign invariance and threshold
implications are checked. Theorem II now constructs the compact root rotations
under its original hypotheses; see its
[verification record](docs/knowledge/reviews/abptv-theorem-two-2026-11-04.md).
Theorem I now constructs the normalized homomorphisms under its original
hypotheses; see [its verification record](docs/knowledge/reviews/abptv-theorem-one-2026-11-04.md).
The [Section 5 results](docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/05_pseudospherical_representations/topics.md)
give compact extension and the distinguished subquotient under explicit
hypotheses. The full compact extension in Proposition 5.2 and the distinguished
constituent for the groups in the paper remain proposed. The [Section 8 results](docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/08_real_parameters/topics.md)
give the centralizer, the unipotent radical, and normalization in stages.
The full reduction to real infinitesimal character in Proposition 8.1 remains
proposed.

The workshop requires checked Lean proofs, agreement between the written
and formal statements, and records of the checked revisions, dependencies,
and axioms. These remain completion criteria for each division. A theorem
proved under named analytic hypotheses must retain those hypotheses until
the analytic results have themselves been proved; it must not be presented
as an unconditional formalization of Theorem A or Theorem B.

The [mathlib survey](docs/knowledge/reviews/abptv-mathlib-survey.md) identifies
existing foundations and distinguishes algebraic induction from the
normalized smooth induction used in the paper. The
[verification record](docs/knowledge/reviews/abptv-verification.md) records
the checks actually performed on this contribution.

The [shared-foundation assessment](docs/knowledge/reviews/abptv-realcoveringgroup-reuse.md)
examines Jiajun Ma's `realcoveringgroup` project. Its existing algebraic
double-cover and genuine-representation declarations are relevant to
Divisions I and III. The double-cover module is now imported unchanged from
the pinned source and has been checked with Lean 4.33. The proposed
Harish-Chandra and analytic definitions there remain planned.

## Repository and reproducibility

This private repository derives from
[Langlandsproject/Langlands](https://github.com/Langlandsproject/Langlands)
at revision `64203c5ffe43d9cb599d3b13b68237fbae150c77` and retains its history.
The `upstream` remote refers to that repository; `origin` refers to
[kdwong/ABPTV](https://github.com/kdwong/ABPTV).
The initial working branch is `codex/abptv-blueprint`.
The original paper remains outside the repository; the mathematical entries
cite the publication.

The inherited Lean project fixes `leanprover/lean4:v4.33.0` and mathlib
revision `db584cd6d46c92f209a44c0f1c829460d327499d` in its manifest.
The [local environment record](docs/knowledge/reviews/abptv-lean-environment.md)
records the installation of Lean 4.33, the prepared mathlib files, and
the successful library import check. The inherited Langlands sources
have not been subjected to a complete project build in this contribution.

The Markdown blueprint follows the original repository's conventions.
For a local preview, use `tools.knowledge.check`,
`tools.knowledge.lean_reverse_check`, and `tools.knowledge.publish`
from the mdblueprint package. A preview of the private work should remain
local or use hosting whose access is restricted to the collaborators.

Mathematical attribution belongs to the cited authors. The commutator-pairing
lemma has undergone source review, formal verification, and alignment review.
The remaining exposition is submitted for independent mathematical review.
