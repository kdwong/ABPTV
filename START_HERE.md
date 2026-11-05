# ABPTV: Start Here

This is the local outline of the ABPTV formalization project.
Open **ABPTV.code-workspace** to return to this project in Visual Studio Code.
Press **Ctrl+Shift+V** to read this page as a Markdown preview.
Press **Ctrl+Shift+O** to navigate its sections.

Open [progress.html](progress.html) directly in a browser for the offline
progress record. Its status list, section totals, search, and filters work
without an internet connection or a running preview. Each mathematical entry
retains its short Lean proof status, such as `proved`, `formalized`, or `staged`.

To update the saved record, edit the dated events and verification results in
`docs/progress.json`, then regenerate the page from the current mathematical
entries. From this repository, use:

```powershell
& ../tmp/mdblueprint/.venv/Scripts/python.exe scripts/update_progress.py
```

The command updates the page's timestamp and derives every mathematical status
from its source entry. It does not compile Lean or publish changes.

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

The [section catalogue](docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/topics.md)
arranges the proved results, definitions, and outstanding assertions by paper
section. General prerequisites appear first. Section 4 presents four separate
root-rotation results: two construction theorems, the existing period theorem,
and the existing spectral corollary. The former combined entry is a proof
overview. The three comparisons A1.1–A1.3 and both construction theorems
are proved under their stated hypotheses. Compact-type applications and supplementary assertions follow.
The entries use the project's mdblueprint notation; the generated local
mathematical site provides the fully rendered formulas and linked concepts.

## 2. The eight divisions

| Division | Subject | First mathematical statement |
|---|---|---|
| I | Central double covers and lattices | [Commutator pairing](docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/02_central_characters/central_cover_pairing.md) |
| II | Rank-one Weyl operators | [Operators and eigenspaces](docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/13_intertwining_operators/01_weyl_operators/rank_one_weyl_operator.md) |
| III | Pseudospherical types and distinguished factors | [Pseudospherical compact types](docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/04_pseudospherical_principal_series/02_compact_types/pseudospherical_types.md) |
| IV | Classical petite Weyl constituents | [Equality of Weyl constituents](docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/12_classical_petite_types/petite_weyl_constituents.md) |
| V | Intertwining operators and invariant forms | [Unitarity criterion](docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/13_intertwining_operators/02_invariant_forms/distinguished_unitarity_criterion.md) |
| VI | Classical injection for real parameters | [Real-parameter theorem](docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/13_intertwining_operators/04_classical_injection/real_classical_injection.md) |
| VII | Reduction for complex parameters | [Classical injection](docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/13_intertwining_operators/04_classical_injection/classical_injection.md) |
| VIII | Howe correspondence and unitarity equivalence | [Metaplectic theorem](docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/14_theta_correspondence/theta_unitarity_equivalence.md) |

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

The [foundational notation entry](docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/01_introduction/notation.md)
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
The [lattice radical lemma](docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/03_root_lattices/lattice_radical.md)
now has checked proofs of reduction modulo two, alternation, the dual-lattice radical
identity, and the center formula under the prescribed commutator hypothesis, in
[LatticeRadical.lean](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/LatticeRadical.lean)
and [LatticeCoverCenter.lean](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/LatticeCoverCenter.lean).
The [verification record](docs/knowledge/reviews/abptv-lattice-radical-verification-2026-11-03.md)
records the exact scope and checks.

## 4. Locate the material

- [ABPTV.md](ABPTV.md): full outline and principal theorem statements.
- [Section catalogue](docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/topics.md): definitions, statements, and proofs in paper order.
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
The general Lie-group form of Proposition 2.2 remains open in the formalization.
The [section catalogue](docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/topics.md)
records the numbers of proved results, formalized definitions, and proposed
assertions by paper section.

ABPTV Definition 4.9 is formalized on specified normalized root rotations
in [PseudosphericalTypes.lean](lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/PseudosphericalTypes.lean).
Root-rotation Theorems I and II and the three comparisons A1.1–A1.3 are proved
under their unchanged hypotheses.
The [current status review](docs/knowledge/reviews/abptv-project-status-2026-11-05.md)
records the hypotheses of the Section 5 and Section 8 results and the remaining
assertions in Propositions 5.2 and 8.1. ABPTV Theorems 1.4 and 1.5 remain open
in the formalization.

## 6. Continue the current proof

Use the [current workflow](docs/02-agent-workflow.md). Before editing, inspect
ongoing work and assign disjoint files. Select an outstanding original
assertion from [Section 4](docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/04_pseudospherical_principal_series/topics.md)
or [Section 5](docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/05_pseudospherical_representations/topics.md),
then establish the next hypothesis needed to apply its proved prerequisites.

The Section 5 catalogue places the original assertions first and groups the
supporting results by their mathematical role. Reuse the root-rotation
construction, compact extension, multiplicity-one, and character-counting
results under their precise hypotheses. Do not begin a second proof of an
established prerequisite merely because its original application remains open.

For a local refresh after a coherent set of changes, use
`python scripts/refresh_blueprint.py`; open the result with
`python scripts/open_blueprint.py --prepared`. The
[publishing instructions](docs/publishing.md) give the path options and
concurrency precautions. Verification of prose changes does not require a new
whole-project Lean build.

The general unitary Shimura conjecture remains distinguished from the two
principal theorems of ABPTV.
