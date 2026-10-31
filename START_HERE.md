# ABPTV: Start Here

This is the local outline of the ABPTV formalization project.
Open **ABPTV.code-workspace** to return to this project in Visual Studio Code.
Press **Ctrl+Shift+V** to read this page as a Markdown preview.
Press **Ctrl+Shift+O** to navigate its sections.

## 1. Read the mathematical blueprint

For the rendered mathematical pages, use **Terminal > Run Task >
ABPTV: View mathematical blueprint** in Visual Studio Code.
Keep that task running while reading. It opens the
[ABPTV catalogue](http://127.0.0.1:8765/RepresentationTheory/RealCoveringGroups/index.html)
in the browser.

The [ABPTV dependency graph](http://127.0.0.1:8765/dep_graph_document.html?topic=RepresentationTheory.RealCoveringGroups)
opens the ABPTV entries and their mathematical dependencies directly.
The catalogue also has an **Open the ABPTV dependency graph** link.
Click a statement to read its mathematical content and prerequisites.
Use **Zoom in** to enlarge the graph and drag to move it; **Reset view**
restores the complete graph. Admission status and Lean verification are
recorded separately; the commutator-pairing lemma and the finite-group case
of Proposition 2.2 have checked Lean proofs.

The catalogue is the formatted mathematical blueprint. The Markdown
documents below are its editable sources and the project reading guide.

The [complete blueprint](ABPTV.md) contains the principal statements,
their proof dependencies, conventions, and the proposed divisions of work.
The principal targets are ABPTV Theorems 1.4 and 1.5.

The [catalog of mathematical entries](docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/topics.md)
lists the proposed definitions, lemmas, and theorems.
The entries use the project's mdblueprint notation; the generated local
mathematical site provides the fully rendered formulas and linked concepts.

## 2. The eight divisions

| Division | Subject | First mathematical statement |
|---|---|---|
| I | Central double covers and lattices | [Commutator pairing](docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/central_cover_pairing.md) |
| II | Rank-one Weyl operators | [Operators and eigenspaces](docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/rank_one_weyl_operator.md) |
| III | Pseudospherical types and distinguished factors | [Pseudospherical compact types](docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/pseudospherical_types.md) |
| IV | Classical petite Weyl constituents | [Equality of Weyl constituents](docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/petite_weyl_constituents.md) |
| V | Intertwining operators and invariant forms | [Unitarity criterion](docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/distinguished_unitarity_criterion.md) |
| VI | Classical injection for real parameters | [Real-parameter theorem](docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/real_classical_injection.md) |
| VII | Reduction for complex parameters | [Classical injection](docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/classical_injection.md) |
| VIII | Howe correspondence and unitarity equivalence | [Metaplectic theorem](docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/theta_unitarity_equivalence.md) |

The corresponding [eight tasks](https://github.com/kdwong/ABPTV/issues)
record prerequisites and criteria for completion.
Divisions I and the abstract identities in II are suitable initial tasks
for two contributors. Their application to the actual groups requires
the constructions and comparison theorems in III and V.

## 3. Read the formal proofs

The commutator-pairing lemma in Division I is proved in
[CommutatorPairing.lean](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/CommutatorPairing.lean).
Open this file in Visual Studio Code. The final theorem
`Langlands.RealCoveringGroups.commutatorPairing_spec` contains all clauses.
It imports Jiajun Ma's unchanged `AlgebraicDoubleCover` definition.
The [verification record](docs/knowledge/reviews/abptv-commutator-pairing-verification.md)
records the compiler, dependency revisions, alignment review, and axiom checks.

The finite-group case of ABPTV Proposition 2.2 is proved in
[FiniteClassification.lean](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/FiniteClassification.lean).
Its final theorem, `Langlands.RealCoveringGroups.finite_central_character_spec`,
states existence, uniqueness up to equivalence, the dimension-square formula,
and the induced-representation decomposition. The preceding files contain
the character-vanishing, existence, orthogonality, and induction arguments.
See the [verification record](docs/knowledge/reviews/abptv-proposition-2-2-verification.md).

The next assertion in Division I is the
[lattice radical lemma](docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/lattice_radical.md).

## 4. Locate the material

- [ABPTV.md](ABPTV.md): full outline and principal theorem statements.
- [Mathematical entries](docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/topics.md): definitions, statements, and written proofs.
- [Mathlib survey](docs/knowledge/reviews/abptv-mathlib-survey.md): existing formal foundations.
- [External references](docs/knowledge/reviews/abptv-external-references.md): exact sources and remaining analytic prerequisites.
- [Source conventions](docs/knowledge/reviews/abptv-source-conventions.md): normalization and indexing questions.
- [Verification record](docs/knowledge/reviews/abptv-verification.md): checks performed on the blueprint.
- [Lean project](lean/): inherited Langlands declarations and prescribed dependencies.

## 5. Current status

The outline is available locally and in the
[private repository](https://github.com/kdwong/ABPTV).
The commutator-pairing lemma and the finite central-character theorem,
together with the latter's intermediate results, have checked Lean proofs.
The Lie-group extension of Proposition 2.2 remains separate. The mathematical
entries remain in the staged blueprint because their prerequisite notation
has not yet been admitted; this does not alter the checked Lean proofs.

The Lean 4 extension and Lean **4.33.0** are installed. Lean 4.33.0 is
the default version and is selected correctly by this project.
The prescribed dependency sources and precompiled mathlib files are
prepared. A full `import Mathlib` check succeeded. The
[local environment record](docs/knowledge/reviews/abptv-lean-environment.md)
contains the versions and checks.
Jiajun Ma's pinned source prescribes Lean **4.24.0**. Its unchanged
double-cover and genuine-representation modules have been checked with this
project's Lean **4.33.0**.

## 6. The next session

1. Review Divisions I and II with the collaborator and divide the initial work.
2. Read the commutator-pairing and finite central-character proofs and their
   verification records.
3. Continue with the lattice radical lemma in Division I.
4. Review the shared notation entry before admitting these blueprint entries.

The general unitary Shimura conjecture remains distinguished from the two
proved theorems that constitute the principal targets.
