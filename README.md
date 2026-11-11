# ABPTV: unitary Shimura correspondences

This private mathematical project develops a formalization blueprint for
Adams--Barbasch--Paul--Trapa--Vogan, *Unitary Shimura correspondences for
split real groups* (JAMS 20, 2007).

## Formalization progress

The 11 November 2026 report distinguishes the **61 numbered paper entries**
from the supporting mathematical entries.

| Numbered paper entries | Count |
| --- | ---: |
| Proved in Lean | 7 |
| Definition formalized | 7 |
| Partially formalized | 23 |
| Not formalized | 22 |
| Conjecture | 2 |

Each numbered entry has a visible status in the blueprint and offline report,
with an explanation of the verified part and the outstanding assertion.
Partial coverage does not establish the full paper theorem. Lemma 4.20 uses
the stated algebraic $(\mathfrak g,K)$-module formulation.

The following counts concern **supporting entries**, which may contribute to
several numbered results.

| Paper section | Proved | Formalized definitions | Staged |
| --- | ---: | ---: | ---: |
| [§4. Pseudospherical principal series](docs/knowledge/paper/04.md#compact-types-and-principal-series) | 52 | 6 | 0 |
| §5. Pseudospherical representations of nonlinear groups | 56 | 1 | 3 |

The Lean proofs of Lemmas 4.18–4.20 are published together under **Compact types and principal series**. Lemmas 4.19 and 4.20 use the algebraic $(\mathfrak g,K)$-module category. Section 4 also contains an organizational overview of the root-rotation proofs. The two principal unitarity theorems remain open in the formalization.

The remaining Section 5 assertions concern compact extension, central-character classification, normalizer transitivity, infinitesimal characters, and the distinguished constituent.

- [Full progress report](progress.html). On GitHub, select **Download raw file** and open `progress.html` in a browser.
- [Blueprint and principal statements](ABPTV.md), [section catalogue](docs/knowledge/nodes/RepresentationTheory.RealCoveringGroups/topics.md), and [published Lean checkpoint](https://github.com/kdwong/ABPTV/commit/2697ca6cdc39fa7d3dd96b4291fa43c6f9c60a9c).

For local reading, open [ABPTV.code-workspace](ABPTV.code-workspace) in
Visual Studio Code and read [Start Here](START_HERE.md).

The project retains the history and definitions of
[Langlandsproject/Langlands](https://github.com/Langlandsproject/Langlands).
It also directly imports Jia-Jun Ma's
[realcoveringgroup](https://github.com/jiajunma/realcoveringgroup) definitions
of algebraic double covers, genuine representations, and matrix groups at a
fixed revision. ABPTV has its own theorem programme and progress record.
The [shared-foundation assessment](docs/knowledge/reviews/abptv-realcoveringgroup-reuse.md)
explains the actual uses and the recommended relationship between the projects.
The inherited Lean project is under [lean](lean), with its prescribed
version recorded in [lean-toolchain](lean/lean-toolchain).

---

# A Knowledge Base for the Langlands Program

## Goal

Build the **Stacks Project for the Langlands program** — but not the
way Stacks was built. The intended division of labour, applied
uniformly to **both** the knowledge graph and the Lean library, is:

- **AI writes** the bulk of the content: blueprint nodes,
  natural-language proofs, Lean definitions and proofs, and alignment
  back to the graph.
- **Humans review**: mathematical correctness, taste, scope, naming,
  source provenance, the architecture of the DAG itself, and Lean-side
  decisions (Mathlib idioms, naming, instance design, smoothness vs.
  property typeclass placement, etc.).

The Lean library is not exempt from this; it follows the same
AI-writes / human-reviews discipline, with the human review bar set by
the standards a Mathlib reviewer would apply.

On top of that knowledge layer, the second goal is to grow a **shared
Lean foundational library** that is the right base for formalizing
Langlands-program research papers — the definitions, structural
theorems, and conventions that individual paper formalizations can
all build on without re-deriving the same scaffolding. The knowledge
graph dictates *what* belongs in that base; the Lean library realizes
it; the issue-per-node workflow keeps the two synchronized.

The project therefore has two coupled deliverables:

1. A directed acyclic graph of mathematical nodes (definitions, lemmas,
   theorems, examples, proof plans) written in Markdown + KaTeX and
   published as a static knowledge site.
2. A Lean 4 library with pinned Mathlib dependencies that formalizes selected
   nodes and reports its alignment back into the knowledge graph, and
   is structured so that paper-specific formalizations can sit cleanly
   on top.

The mathematical database is the source of truth and is independent of
the Lean side; the Lean side cites stable node IDs but does not dictate
the organization of the mathematics.

## Scope

Top-level themes are catalogued in
[`docs/00-project-outline.md`](docs/00-project-outline.md). The current
working surface is **Algebraic Groups and Homogeneous Spaces**:
Borel–Tits–Bruhat–Tits theory, root data and Coxeter combinatorics,
rational forms and dual groups, Brylinski–Deligne covers, homogeneous
and spherical spaces, buildings, and the Kottwitz / Kaletha structures
needed downstream.

The *relative* Langlands viewpoint is part of the organizing
philosophy: classical group cases are treated as special cases of
spaces with group action.

## Repository layout

```
docs/
  00-project-outline.md         Editorial principles and theme catalog
  publishing.md                 How to build and deploy the site
  knowledge/
    mdblueprint.yml             Site config (title, macros, references)
    nodes/<topic>/<id>.md       The DAG — every node lives here
    nodes/<topic>/topics.md     Human catalog (not a DAG edge)
    references/, sources/       Bibliography and source extracts
    staged/, reviews/, requests/  Pipeline working dirs (non-durable)
  superpowers/specs/            Design specs for project decisions
lean/
  lakefile.lean                 Library configuration and pinned dependencies
  LanglandsLean/                Lean library, mirroring topic layout
references/                     PDF references (Borel, Humphreys, Springer)
scripts/publish_md.py           Build + verify + sync entry point
```

The [project status review](docs/knowledge/reviews/abptv-project-status-2026-11-05.md)
records the current totals and distinguishes admitted entries, proved results,
formalized definitions, and proposed assertions.

## How to join

This project is built for — and by — **mathematicians**. You do not
need Lean experience or a software background: the intended workflow is
that an AI coding agent ("vibecoding" tools such as Claude Code, Codex,
or Cursor) does the writing, and you supply the mathematical judgment.
The agent picks up its standing instructions automatically from
[`AGENTS.md`](AGENTS.md); your job is the part it cannot be trusted
with.

Getting started takes three steps:

1. Clone the repo and open your AI coding agent at the repo root.
2. Pick a small goal from the roadmap in
   [`docs/TODO.md`](docs/TODO.md) (or an open GitHub issue).
3. Tell the agent what you are taking on; review the mathematics it
   drafts; let it run the structural check; open a PR that names the
   node ids you touched.

### Where you can contribute

- **Author knowledge nodes.** Take a goal from
  [`docs/TODO.md`](docs/TODO.md), have the agent draft the
  definitions/theorems as Markdown nodes, and shape the statements
  until they are the ones you would put in a survey you signed.
- **Review existing nodes.** Every node carries `verification` and
  `generality` blocks that are meant for expert eyes: is the statement
  correct, at the right generality, with honest hypotheses? Fixing a
  wrong verdict is as valuable as a new node.
- **Curate the DAG.** The dependency structure (`uses:` edges, topic
  membership) is mathematics, not plumbing — flagging a wrong or
  missing dependency is a real contribution.
- **Bind sources.** Attach precise references (book/page spans against
  the registered library in `docs/knowledge/mdblueprint.yml`, e.g.
  Bruhat–Tits I/II or Kaletha–Prasad) to nodes that lack provenance;
  see
  [the reference library](docs/knowledge/mdblueprint.yml).
- **Propose scope.** The theme catalog in
  [`docs/00-project-outline.md`](docs/00-project-outline.md) lists the
  long-run surface (trace formulas, Shimura varieties, …). Argue for
  what should be blueprinted next, and register the references it
  needs.
- **Formalize in Lean** (optional). For those inclined: the
  issue-per-node pipeline below turns admitted nodes into Lean, with
  the Lean LSP MCP as the day-to-day interface.

The one hard rule: **AI writes, humans review** — nothing becomes an
admitted node without a mathematician having read it.

## How development works

Follow [Identify → Blueprint → Formalize → Link](docs/02-agent-workflow.md).
The workflow specifies the choice of the next mathematical assertion,
proof organization, focused verification, and coordination of simultaneous
work. [AGENTS.md](AGENTS.md) locates the binding design requirements.

Reuse the existing definitions and proved results. Completion of an original
theorem requires its original hypotheses and conclusion; a conditional
auxiliary theorem has its own, narrower completion criterion. The section
catalogues distinguish these assertions.

## Publishing

For the local mathematical blueprint, use:

```bash
python scripts/refresh_blueprint.py
python scripts/open_blueprint.py --prepared
```

The refresh checks and prepares a complete replacement before changing the
served site. It does not run a Lean build or update a remote repository.
An unchanged source does not require another refresh.

Remote publication uses `scripts/publish_md.py` and is a separate action.
See [publishing](docs/publishing.md) for paths, verification, and options.

## Lean library

```bash
# Full build — only when explicitly checkpointing
cd lean && lake build
```

For day-to-day proof iteration use the Lean LSP MCP, not shell builds.
`lake build` is reserved for explicit checkpoint, CI parity, or release
validation; it is too heavy for ordinary work.

### Key conventions

- **Group scheme over `S`.** Use Mathlib's typeclass-on-scheme idiom:

  ```lean
  (G S : Scheme) [G.Over S] [GrpObj (Scheme.asOver G S)]
  ```

  Property typeclasses (`IsAffineHom`, `LocallyOfFiniteType`, …) sit
  on the structure morphism `G ↘ S`. Do **not** introduce bundled
  abbreviations like `GroupScheme S := Grp (Over S)`; they do not
  match what Mathlib lemmas consume.

- **Project aggregator typeclasses.**
  [`lean/LanglandsLean/AlgebraicGeometry/IsAlgebraicGroup.lean`](lean/LanglandsLean/AlgebraicGeometry/IsAlgebraicGroup.lean)
  defines

  ```lean
  IsAffineGroupScheme G S = GrpObj (asOver G S) + IsAffineHom (G ↘ S)
  IsAlgebraicGroup    G S = IsAffineGroupScheme G S + LocallyOfFiniteType (G ↘ S)
  ```

  with forwarder instances so the aggregator and the underlying
  Mathlib stack are two-way synonyms. **Smoothness is not part of
  `IsAlgebraicGroup`** — `μ_n` and `α_p` in characteristic `p` are
  algebraic but not smooth. Smoothness enters as
  `[Smooth (G ↘ S)]` where the theory requires it.

- **Full discussion.**
  [`docs/superpowers/specs/2026-05-23-affine-algebraic-group-design.md`](docs/superpowers/specs/2026-05-23-affine-algebraic-group-design.md)
  and
  [`lean/LanglandsLean/AlgebraicGeometry/Conventions.lean`](lean/LanglandsLean/AlgebraicGeometry/Conventions.lean).

## Blueprint system

This project uses [**mdblueprint**](file:///Users/hoxide/mycodes/mdblueprint),
a Markdown-based knowledge pipeline. mdblueprint is **hand-rolled and
provisional** — it is the system we use today, not a long-term
commitment.

The source of truth is intentionally kept thin and portable: per-node
Markdown files with YAML frontmatter, KaTeX math, and `[[node:id]]`
cross-references. The DAG lives in `uses:` fields, not in any
tool-specific format. If a better blueprint system appears later
(richer Lean cross-linking, better graph UI, mainline tooling, etc.),
**migration cost is expected to be low** — a mechanical rewrite of
frontmatter and link syntax, not a re-authoring of the mathematics.
Keep this in mind when extending mdblueprint: don't entangle node
content with mdblueprint-specific features that wouldn't survive a
migration.

It does **not** use PFR-style `lean-blueprint`, plasTeX, or any
`lean/blueprint/src/*.tex` setup. If a `lean/blueprint/` directory
appears here it is deprecated scaffolding from an earlier misstep —
ignore or delete it after confirming with the maintainer.

Node format reference: `~/mycodes/mdblueprint/docs/node-format.md`,
`~/mycodes/mdblueprint/docs/math-authoring.md`. KaTeX delimiters
(`\(...\)`, `\[...\]`) are preferred over `$...$`; project-wide math
macros live under `math.macros` in `docs/knowledge/mdblueprint.yml`;
`[[node:id|label]]` cross-references must live outside math
delimiters.

## Pointers

- Roadmap and small goals: [`docs/TODO.md`](docs/TODO.md)
- Project outline and theme catalog:
  [`docs/00-project-outline.md`](docs/00-project-outline.md)
- Standing agent instructions (read before editing): [`AGENTS.md`](AGENTS.md)
- Publishing details: [`docs/publishing.md`](docs/publishing.md)
- Affine group scheme design spec:
  [`docs/superpowers/specs/2026-05-23-affine-algebraic-group-design.md`](docs/superpowers/specs/2026-05-23-affine-algebraic-group-design.md)
- Current project: [kdwong/ABPTV](https://github.com/kdwong/ABPTV).
  The inherited Langlands project history remains in this repository.
