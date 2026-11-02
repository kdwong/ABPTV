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
| I | Central double covers and lattices | [Commutator pairing](docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/central_cover_pairing.md) |
| II | Rank-one Weyl operators | [Operators and eigenspaces](docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/rank_one_weyl_operator.md) |
| III | Pseudospherical types and distinguished factors | [Pseudospherical compact types](docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/pseudospherical_types.md) |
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

The [foundational notation entry](docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/notation.md)
now defines the compatible choices explicitly.
Its covering and Hermitian constituents are treated in
[CoveringSubgroups.lean](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/CoveringSubgroups.lean)
and [InvariantHermitianForms.lean](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/InvariantHermitianForms.lean).
The additional foundations are now in
[CartanInvolution.lean](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/CartanInvolution.lean),
[SmoothLocallyFinite.lean](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/SmoothLocallyFinite.lean),
and [HarishChandraModules.lean](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/HarishChandraModules.lean).
The shared algebraic-group foundations are
[RealPoints.lean](lean/LanglandsLean/AlgebraicGeometry/RealPoints.lean) and
[CentralIsogeny.lean](lean/LanglandsLean/AlgebraicGroups/ReductiveGroups/CentralIsogeny.lean).
The Lie-theoretic continuation adds
[CartanDecomposition.lean](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/CartanDecomposition.lean),
[AlgebraicSubgroup.lean](lean/LanglandsLean/AlgebraicGeometry/AlgebraicSubgroup.lean),
[GeometricSubgroups.lean](lean/LanglandsLean/AlgebraicGroups/ReductiveGroups/GeometricSubgroups.lean),
and [LieRootSystem.lean](lean/LanglandsLean/AlgebraicGroups/RootData/LieRootSystem.lean).
The three principal definitions are now in
[SplitRealGroup.lean](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/SplitRealGroup.lean),
[CentralDoubleCover.lean](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/CentralDoubleCover.lean),
and [HermitianHarishChandraModules.lean](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/HermitianHarishChandraModules.lean).
The [current verification record](docs/knowledge/reviews/abptv-notation-definition-verification-2026-11-01.md)
distinguishes these conditional definitions from the three remaining
existence and comparison theorem goals, which are linked from the notation entry.
The [lattice radical lemma](docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/lattice_radical.md)
remains a subsequent algebraic target.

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
The Lie-group extension of Proposition 2.2 remains separate. The 28 completed
result entries have status **proved**, and the 17 checked definition entries
have status **formalized**. They are under
`docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/`.
The remaining proposed assertions are still under `staged/`.

ABPTV Definition 4.9 is formalized on specified normalized root rotations
in [PseudosphericalTypes.lean](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/PseudosphericalTypes.lean).
The rank-one geometric assertions and Proposition 5.2 remain separate goals;
see the [verification record](docs/knowledge/reviews/abptv-pseudospherical-verification-2026-11-01.md).

## 6. The next session

1. Review Divisions I and II with the collaborator and divide the initial work.
2. Read the commutator-pairing and finite central-character proofs and their
   verification records.
3. Address the separate real-point Lie-structure, Borel--Cartan comparison,
   and connected-cover existence goals, retaining the existing definitions.
4. Complete the lattice radical lemma before its application to the actual covering group.

The general unitary Shimura conjecture remains distinguished from the two
proved theorems that constitute the principal targets.
