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
opens the 24 ABPTV entries and their mathematical dependencies directly.
The catalogue also has an **Open the ABPTV dependency graph** link.
Click a statement to read its mathematical content and prerequisites.
Use **Zoom in** to enlarge the graph and drag to move it; **Reset view**
restores the complete graph. All entries are drafts awaiting formal proof.

The catalogue is the formatted mathematical blueprint. The Markdown
documents below are its editable sources and the project reading guide.

The [complete blueprint](ABPTV.md) contains the principal statements,
their proof dependencies, conventions, and the proposed divisions of work.
The principal targets are ABPTV Theorems 1.4 and 1.5.

The [catalog of mathematical entries](docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/topics.md)
lists the 24 proposed definitions, lemmas, and theorems.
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

## 3. Begin with the shared double-cover definitions

The first proposed proof is the commutator-pairing lemma in Division I.
Before writing its formal statement, read the
[assessment of Jiajun Ma's existing definitions](docs/knowledge/reviews/abptv-realcoveringgroup-reuse.md).
His algebraic double-cover definition and genuine-representation predicate
are relevant common foundations. A common Lean version must be checked
before those declarations are shared.

The next mathematical assertions are the
[finite central-character theorem](docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/finite_central_character.md)
and the [lattice radical lemma](docs/knowledge/staged/RepresentationTheory.RealCoveringGroups/lattice_radical.md).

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
All 24 new mathematical entries are drafts. The ABPTV proofs have not yet
been formalized in Lean.

The Lean 4 extension and Lean **4.33.0** are installed. Lean 4.33.0 is
the default version and is selected correctly by this project.
The prescribed dependency sources and precompiled mathlib files are
prepared. A full `import Mathlib` check succeeded. The
[local environment record](docs/knowledge/reviews/abptv-lean-environment.md)
contains the versions and checks.
Jiajun Ma's covering-group project currently prescribes Lean **4.24.0**;
compatibility of the shared declarations is the first preparation step.

## 6. The next session

1. Review Divisions I and II with the collaborator and divide the initial work.
2. Check Jiajun Ma's existing definitions against the prescribed Lean 4.33
   and mathlib versions before sharing those declarations.
3. Prepare the formal statement of the commutator-pairing lemma using the
   existing algebraic double-cover definition.
4. Prove well-definedness, multiplicativity, alternation, and the assertion
   identifying the image of the center with the radical.

The general unitary Shimura conjecture remains distinguished from the two
proved theorems that constitute the principal targets.
