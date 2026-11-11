# Local blueprint and publication

The sources form one ABPTV project. `docs/knowledge/paper/` follows the
fourteen sections of the paper; supporting entries and staged statements
are included in the same site. The standalone `progress.html` is the
tracked offline report. The complete generated blueprint is kept outside
the source repository.

## Offline progress report

From the repository root:

```text
python scripts/update_progress.py
```

Open `progress.html` directly in a browser. Its mathematical catalogue and
statuses remain readable without a network connection or JavaScript.
`docs/progress.json` supplies the dated progress record; the mathematical
entries and `docs/knowledge/paper/status.json` supply the coverage labels.
The milestone checklist is shared by this page and the README. The same command
updates both, deriving mathematical completion from the numbered-result statuses.

## Complete local blueprint

The existing Markdown compiler is
[mdblueprint](https://github.com/gametheoryinlean/mdblueprint). Use a checkout
with its Python dependencies installed. Set `MDBLUEPRINT_ROOT` to that checkout
when using another location, including for the test suite. The default local checkout is
`../tmp/mdblueprint`, with its virtual environment at `.venv/`.

```text
python scripts/refresh_blueprint.py
python scripts/open_blueprint.py --prepared
```

For another installation, pass `--mdblueprint-root <checkout>`,
`--python <python-interpreter>`, and `--site <generated-site-directory>`
to the refresh command. The default site is `../tmp/site`. Pass the same
`--site` to `open_blueprint.py` when choosing another output directory.
The VS Code workspace provides the corresponding refresh and reading tasks.

The refresh command checks a stable copy of the sources, validates knowledge
and Lean references, generates the pages, and replaces the preview only after
the checks pass. It performs no Lean compilation. `publication.json` in the
generated site records the source hashes and the checks performed.

## Verification and publication

Before publishing changes to mathematics or Lean:

1. Run `lake build` from `lean/`. Its default root includes all published
   project modules, including the proofs of Lemmas 4.18–4.20.
2. Run `python -X utf8 scripts/lint_design.py` and
   `python -m pytest tests` with the mdblueprint Python environment.
3. Refresh the blueprint. Require zero knowledge errors, zero
   reverse-reference cross-mismatches, and valid generated references.
4. Regenerate `progress.html`; inspect the numbered statuses and the
   Section 4 page. Walk `03-review-checklist.md`.
5. Publish the reviewed source changes to this repository's `main` branch
   when authorized. Record the exact checked revision and any remaining
   mathematical limitations.

The repository does not deploy to another project's website. Source revisions
and attribution for shared definitions remain in the dependency records.
