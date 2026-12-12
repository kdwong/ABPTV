"""Check the separate counts for the proof of 8.1, its supplementary results, and its exposition."""
import hashlib
import json
import re

from inventory import ROOT, git, source_text

DIRECTORY = ROOT / "reduction/verification/proposition-8-1"


def read(path):
    return json.loads(path.read_text(encoding="utf8"))


def closure(roots, graph):
    seen = set()
    pending = list(roots)
    while pending:
        module = pending.pop()
        if module in seen or module not in graph:
            continue
        seen.add(module)
        pending.extend(graph[module]["imports"].split())
    return seen


def check_written_material(revision, pages):
    """Measure the section pages, both catalogues, and only the related sections of the design ledger."""
    catalogues = read(DIRECTORY / "catalogues.json")["catalogues"]
    ledger = read(DIRECTORY / "ledger.json")
    assert ledger["reference_revision"] == revision
    totals = {"page_files": pages["files"], "catalogue_files": len(catalogues), "ledger_entries": len(ledger["entries"])}
    references = {}
    for edition, catalogue_label in (("reference", "reference"), ("compact", "revised")):
        def edition_text(name):
            if edition == "reference":
                return source_text(git("show", revision + ":" + name))
            return (ROOT / name).read_text(encoding="utf8")

        line_count = pages[edition + "_lines"]
        word_count = pages[edition + "_words"]
        for name, row in catalogues.items():
            text = edition_text(name)
            entry = row[catalogue_label]
            assert hashlib.sha256(text.encode()).hexdigest() == entry["sha256"]
            assert (len(text.splitlines()), len(text.split())) == (entry["physical_lines"], entry["words"])
            line_count += entry["physical_lines"]
            word_count += entry["words"]

        text = edition_text(ledger["file"])
        headings = list(re.finditer(r"(?m)^#{2,5} [^\n]+", text))
        found = {}
        for i, heading in enumerate(headings):
            title = heading.group()
            if title not in ledger["entries"]:
                continue
            assert title not in found
            end = headings[i + 1].start() if i + 1 < len(headings) else len(text)
            section = text[heading.start():end]
            row = ledger["entries"][title][edition]
            assert hashlib.sha256(section.encode()).hexdigest() == row["sha256"]
            assert (len(section.splitlines()), len(section.split())) == (row["lines"], row["words"])
            found[title] = set(re.findall(r"\x60([^\x60\n]+)\x60", section))
            line_count += row["lines"]
            word_count += row["words"]
        assert set(found) == set(ledger["entries"])
        references[edition] = found
        totals[edition + "_lines"] = line_count
        totals[edition + "_words"] = word_count
    assert references["compact"] == references["reference"]
    assert len(set().union(*references["compact"].values())) == ledger["all_original_inline_references"]
    totals["lines_removed"] = totals["reference_lines"] - totals["compact_lines"]
    totals["words_removed"] = totals["reference_words"] - totals["compact_words"]
    return totals


def check_support(graphs, proof_scopes, proof_cut):
    record = read(DIRECTORY / "supplementary-results.json")
    replaced_path = DIRECTORY / "superseded-in-proof.json"
    replaced = read(replaced_path) if replaced_path.exists() else {"files": {}}
    declarations = read(ROOT / "reduction/baseline/declarations.json")
    source = read(ROOT / "reduction/current/statement-comparisons.json")
    obligations = read(ROOT / "reduction/current/source-preservation.json")
    numbered = read(ROOT / "reduction/baseline/numbered-entries.json")
    mapped = read(ROOT / "docs/knowledge/paper/lean-dependencies.json")
    revision = record["reference_revision"]
    removed = set(record["files"])
    absent = {n for n, v in source.items() if v["reconstructed"] is None}
    supplementary = {n for n, v in declarations.items() if v["module"] in removed}
    assert supplementary == set(record["retired_reference_auxiliary_names"])
    proof_archive = {n for row in replaced["files"].values() for n in row["archived_names"]}
    retired_from_proof = proof_archive & declarations.keys()
    assert not retired_from_proof & supplementary
    assert all(set(declarations[n]["entries"]) == {"8.1"} for n in retired_from_proof)
    for path, row in replaced["files"].items():
        assert replaced["reference_revision"] == revision
        original = git("show", revision + ":" + path)
        assert hashlib.sha256(original).hexdigest() == row["original_sha256"]
        assert len(source_text(original).splitlines()) == row["reference_lines"]
        assert (ROOT / path).is_file() != row["deleted"]
    listed = supplementary | retired_from_proof
    assert listed == absent
    section_variables = read(DIRECTORY / "section-variable-comparisons.json")
    assert section_variables["reference_revision"] == revision
    compiled = section_variables["declarations"]
    differing = {n for n, v in source.items() if n not in listed and not v["same_written_statement"]}
    assert differing == compiled.keys()
    for name, evidence in compiled.items():
        row = source[name]
        path = row["path"]
        assert evidence["path"] == path
        assert evidence["reference_header_sha256"] == row["original"]
        assert evidence["reconstructed_header_sha256"] == row["reconstructed"]
        assert evidence["reference_source_sha256"] == hashlib.sha256(git("show", revision + ":" + path)).hexdigest()
        assert evidence["reconstructed_source_sha256"] == hashlib.sha256((ROOT / path).read_bytes()).hexdigest()
        assert evidence["same_universe_parameters"] and evidence["compiled_types_equal_up_to_binder_names"]
    assert not obligations["new_obligations"] and not obligations["removed_obligations"]
    numbered_names = {n for e in numbered.values() for n in e["witnesses"]}
    mapped_names = {n for group in mapped["witnesses"].values() for n in group}
    assert numbered_names <= mapped_names and all(source[n]["same_written_statement"] for n in numbered_names)
    assert not listed & mapped_names
    as_module = lambda path: path.removeprefix("lean/").removesuffix(".lean").replace("/", ".")
    root = ROOT / "reduction"
    roots = {v["module"] for n, v in declarations.items() if n in mapped_names or set(v["entries"]) - {"8.1"}}
    roots.update(as_module(p) for p in mapped["lean_files"].values() if p.startswith("lean/"))
    spherical = read(root / "verification/fpp-example/protected-sources.json")["sha256"]
    roots.update(as_module(p) for p in spherical)
    roots.update("LanglandsLean.RepresentationTheory.RealCoveringGroups." + n
                 for group in read(root / "retained-foundations.json").values() for n in group)
    roots.update(as_module(row["path"]) for row in read(root / "baseline/proof-obligations.json"))
    assert roots == set(record["formal_roots_checked"])
    for graph in graphs.values():
        assert not closure(roots, graph) & removed
    for scopes in proof_scopes.values():
        assert not scopes["imports_including_shared_files"] & removed
    reference_lines = working_lines = 0
    for module, row in record["files"].items():
        assert not (ROOT / row["source"]).exists() and module not in graphs["current"]
        baseline_source = git("show", revision + ":" + row["source"])
        assert hashlib.sha256(baseline_source).hexdigest() == row["reference_sha256"]
        original = graphs["baseline"][module]
        assert original["path"] == row["source"] and int(original["physical"]) == row["reference_lines"]
        reference_lines += row["reference_lines"]
        working_lines += row["previous_working_lines"]
    umbrella = "LanglandsLean.RepresentationTheory.RealCoveringGroups"
    import_lines = len(removed & set(graphs["baseline"][umbrella]["imports"].split()))
    assert import_lines == record["removed_imports_from_umbrella"]
    assert not removed & set(graphs["current"][umbrella]["imports"].split())
    pages = read(DIRECTORY / "documents.json")["files"]
    documents = dict(files=len(pages), reference_lines=0, compact_lines=0, reference_words=0, compact_words=0)
    for name, counts in pages.items():
        original = source_text(git("show", revision + ":" + name))
        revised = (ROOT / name).read_text(encoding="utf8")
        assert hashlib.sha256(revised.encode()).hexdigest() == counts["source_sha256"]
        for version, text in (("reference", original), ("compact", revised)):
            for measure, quantity in (("lines", len(text.splitlines())), ("words", len(text.split()))):
                key = version + "_" + measure
                assert quantity == counts[key]
                documents[key] += quantity
    # Every auxiliary identifier once cited by the paper still has a reference to its proof.
    pattern = re.compile(r"\[\[lean:([^\]|]+)")
    names_in_yaml = re.compile(r"(?m)^\s*-\s*(Langlands\.[\w.'!?]+)\s*$")
    paper = "docs/knowledge/paper/08.md"
    original_names = set(pattern.findall(source_text(git("show", revision + ":" + paper))))
    active = set(pattern.findall((ROOT / paper).read_text(encoding="utf8")))
    for path in (ROOT / "docs/knowledge/nodes").rglob("*.md"):
        page = path.read_text(encoding="utf8")
        active.update(pattern.findall(page))
        if page.startswith("---\n"):
            active.update(names_in_yaml.findall(page.split("---\n", 2)[1]))
    archived = {d["name"] for f in record["files"].values() for d in f["original_declarations"]} | proof_archive
    assert not original_names - active - archived
    summary = dict(
        formally_required_section_files_net_reduction=proof_cut,
        supplementary_files_withdrawn=len(removed),
        reference_supplementary_lean_lines=reference_lines,
        working_supplementary_lean_lines_before_withdrawal=working_lines,
        umbrella_imports_removed=import_lines,
        total_section_8_lean_reduction=proof_cut + reference_lines + import_lines,
        formal_statement_inventory=len(source),
        reference_paper_lean_citations=len(original_names),
        reference_paper_citations_archived=len(original_names - active),
        protected_import_roots=len(roots),
        retained_identical_statements=len(source) - len(listed) - len(compiled),
        retained_statements_with_shared_section_variables=len(compiled),
        withdrawn_catalogued_auxiliary_statements=len(supplementary),
        superseded_catalogued_auxiliary_statements=len(retired_from_proof),
        numbered_witnesses_identical=len(numbered_names),
        numbered_entries=len(numbered),
        documents=documents,
        written_material_including_ledger=check_written_material(revision, documents),
    )
    documents["lines_removed"] = documents["reference_lines"] - documents["compact_lines"]
    documents["words_removed"] = documents["reference_words"] - documents["compact_words"]
    return summary
