# Publishing the Knowledge Site

The numbered ABPTV index and section pages read `paper/01.md` through
`paper/14.md`. Every numbered entry has an explicit coverage assessment in
`paper/status.json`, linked to its existing mathematical entries. The same
assessment supplies the numbered list in the offline `progress.html`.
The labels distinguish a proved assertion, a formalized definition, partial
coverage, absent formalization, and a conjecture. A proved special case or
prerequisite never establishes completion of the original numbered result.
Partial entries state what is verified and what remains. The supporting-entry
totals are displayed separately from the numbered-result totals.

When a numbered result is completed, review its scope against the original
statement, update its existing evidence records, and change its coverage
assessment. Missing assessments and unknown evidence prevent generation.
Incomplete or unresolved evidence cannot produce a completion label.
These labels report the recorded proof status; refreshing the pages does not
perform a new Lean check.

The ABPTV catalogue follows the paper sections. Its source is the folder
catalogues beneath `nodes/RepresentationTheory.RealCoveringGroups/`.
`scripts/paper_sections.py`, called by `prepare_preview`, renders the section
and subsection guides with links to the existing theorem pages. It derives
proof counts from the current entries and keeps their canonical URLs unchanged.
The source folder arrangement therefore also appears in the local preview.
Section 4 presents four separately stated root-rotation results and their
supporting lemmas, followed by compact-type applications and supplementary
results. Its proof tables are
rendered from the source catalogues. Earlier Section 4 subgroup addresses
redirect to their corresponding places in the revised arrangement.

## Local reading and revision

Use `scripts/refresh_blueprint.py` for an ordinary local refresh. From this
repository:

```powershell
python scripts/refresh_blueprint.py
```

The default destination is `../tmp/site`. The command uses the installed
`../tmp/mdblueprint/.venv` Python environment. It first copies the mathematical
entries, Lean sources, and rendering sources into a private temporary
directory. Structural checks, reference checks, generation, and preparation
of the reading guides all use that same copy. The command checks agreement
between the graph, statement records, and statement pages. It does not build
Lean, alter a Pages checkout, commit, or push.

The previous publication remains available if a check or generation fails.
An exclusive lock prevents two refresh commands from replacing the same
destination. The sources must remain unchanged only during the short copying
step. A concurrent save during that step prevents publication; retry after
the save finishes. Later edits to the working project do not affect the
private copy or invalidate its publication. The generated `publication.json`
records the capture time, exact content hashes, and checks performed. These
checks concern the captured sources; they neither compile Lean nor certify
the current working project. A stale lock is never removed automatically:
first check the process recorded in it.

The local refresh applies the narrow compatibility correction in
`scripts/mdblueprint_support.py` while reading Lean declarations. A named
declaration with explicit universe parameters, such as `theorem name.{u}`,
is indexed under its declaration name. Existing successful interpretations
are preserved; the original extractor is retried only after removing that
declaration-head suffix. This corrects missing-reference reports without
changing Lean sources, suppressing diagnostics, or changing proof statuses.

When other work is in progress, prepare a separate publication:

```powershell
python scripts/refresh_blueprint.py --site ../tmp/site-optimized
python scripts/open_blueprint.py --site ../tmp/site-optimized --port 8767 --prepared
```

Choose an unused port. The command does not stop or restart any existing
preview. `--prepared` serves the complete publication without reading newer
catalogues from another task. Reload an already open page after a successful
refresh; preview responses carry `Cache-Control: no-store`.

For another mdblueprint installation, use `--mdblueprint-root PATH`, or set
`MDBLUEPRINT_ROOT`. `--python PATH` selects an interpreter with that checkout's
dependencies. The configured Lean repositories must use project-relative
paths, as in the existing `../../lean` setting, and an explicit revision.
The configuration and its remote source links are preserved in the copy.
The output must be outside the project and mdblueprint source trees; an
existing output must be a generated blueprint directory.

## GitHub Pages publication

Use `scripts/publish_md.py` when a Pages checkout is to be updated.

```bash
python3 scripts/publish_md.py
```

This command:

- checks `docs/knowledge` with mdblueprint;
- runs `lean_reverse_check` to gate on Lean ↔ MD link drift;
- builds a temporary static site;
- applies the ABPTV graph display in `scripts/blueprint_preview.py`;
- verifies the generated graph artifacts;
- runs browser render checks on representative pages;
- syncs the result to `~/mydoc/jiajunma.github.io/Langlands`.

`lean_reverse_check` fails the publish on any `cross_mismatch`
(MD `lean.declarations` and Lean `Blueprint:` markers disagreeing on
which node owns a declaration). Use `--skip-reverse-check` to bypass
it during exploratory work, or `--strict-reverse-links` to also fail
on `lean_only` warnings.

It does not run `lake build`, commit, or push by default. Complete the separate
Lean checkpoint required by the project conventions before a release or a
commit affecting mathematical sources. To publish to GitHub Pages:

```bash
python3 scripts/publish_md.py --commit-pages --push-pages
```

Useful options:

```bash
python3 scripts/publish_md.py --skip-render-check
python3 scripts/publish_md.py --skip-reverse-check
python3 scripts/publish_md.py --strict-reverse-links
python3 scripts/publish_md.py --render-page index.html --render-page dep_graph_document.html
python3 scripts/publish_md.py --build-dir /tmp/langlands-mdblueprint-site
```

Environment variables:

- `MDBLUEPRINT_ROOT`: path to the local mdblueprint checkout.
- `PAGES_ROOT`: path to the local `jiajunma.github.io` checkout.

The script deliberately stages only the `Langlands` subdirectory in the Pages
repository, so unrelated files in that checkout are left alone.

The dependency page opens the ABPTV statements by default. Arrows point from
prerequisites to their dependents. External prerequisites and dependents appear
as individual statements: combining them into subject boxes can create apparent
cycles even when the statement graph is acyclic. The separate subject navigation
view displays links to subjects without dependency arrows.

Both `dep_graph_document.html` and `graph.html` use the same view;
`?topic=...` selects another topic and `?view=subjects` opens subject navigation.

The preview and refresh commands must name the same `--site` directory.
Refreshing `../tmp/site` does not update a preview serving another directory.

The ABPTV catalogue derives its section totals from the published mathematical
entries. The root-rotation overview links to results I–IV. Each linked page
records the status of its own result.
