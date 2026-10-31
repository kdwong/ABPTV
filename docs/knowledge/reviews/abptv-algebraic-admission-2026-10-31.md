---
agent: admission-referee
decision: admit
targets:
  - unitary_shimura.central_cover_pairing
  - unitary_shimura.central_character
  - unitary_shimura.central_character_representation
  - unitary_shimura.genuine_character_support
  - unitary_shimura.central_character_existence
  - unitary_shimura.genuine_central_character_uniqueness
  - unitary_shimura.induced_central_character
  - unitary_shimura.finite_central_character
semantic_audit:
  formal_core: pass
  non_descriptive: pass
  dependency_grounding: pass
  source_reference: waived
  lean_link_vs_alignment: pass
---

# Admission of the checked algebraic results

Date: 2026-10-31.

## Decision and evidence

Admit the eight entries listed above. The six theorem-like entries are
eligible for `status: proved`; the two definition entries are eligible for
`status: formalized`. Their mathematical bodies and Lean declarations are
unchanged by this admission.

The evidence consists of the completed compiler and axiom checks in
[the commutator-pairing verification](abptv-commutator-pairing-verification.md)
and [the finite central-character verification](abptv-proposition-2-2-verification.md),
together with the eight independent alignment reports linked there. Those
reviews already compare the mathematical statements with the complete Lean
assumptions, conclusions, and definitions. No new mathematical assertion is
being certified merely by changing a status label.

## Correction of two unnecessary dependencies

The commutator-pairing statement specifies its groups, surjective homomorphism,
central two-element kernel, pairing, and radical in its own body. Its Lean
proof imports Ma's algebraic double-cover definition and the group-theoretic
library. It does not use the split real group, Cartan involution, root system,
Harish-Chandra modules, or other analytic notions in
`unitary_shimura.notation`.

The central-character definition likewise specifies its group, complex vector
space, representation, center, and character in its own body. Its precise
scalar-action condition is independent of the broader notation entry.

Accordingly, the two `uses: unitary_shimura.notation` links are removed.
They expressed a reading order rather than a mathematical dependency.
Ordinary group and vector-space notions are supplied by the imported
foundational libraries. All dependencies among the eight completed algebraic
entries are retained. No unproved premise is removed from a Lean statement.

The remaining notation entry and the later Lie-group assertions are not
admitted by this decision. The previously corrected dependency from the
finite central-character theorem to pseudospherical types is retained.

## Scope and semantic checks

Every entry contains a precise definition or a fully quantified mathematical
statement; this formal content is the primary content. The commutator and
character-support results impose no finiteness condition on the covering
group. The existence theorem applies to every finite group. Uniqueness,
the dimension formula, and induction retain their stated finite-group scope.
The final classification quantifies over arbitrary irreducible complex
representations and proves finite dimensionality where required.

The definitions retain scalar action on every vector and reuse Ma's original
genuineness predicate. Independent alignment evidence, rather than the mere
presence of a Lean link, supports each status. Source spans are retained
where present; the project explicitly permits source-free foundational
definitions through `sources.require_source_spans: false`.

The admission procedure validated schema, generality, accepted verification,
review evidence, and the dependency graph for each of the eight entries in
dependency order. All five checks passed. The files were moved into the
repository's canonical `nodes/RepresentationTheory.RealCoveringGroups/`
directory and assigned the statuses stated above. The checks ran in dry-run
mode before each move so that the repository's dotted-topic placement was
preserved, instead of the tool's default nested-directory placement.

The initial attempt exposed a defect in the local admission tool: it did
not pass the project's source library to its schema validator, so it rejected
the already registered ABPTV source. The local tool now loads that configuration
in the same manner as the knowledge checker. Its nine admission tests pass,
including a regression check that accepts a registered source and still
rejects an unknown source. No validation requirement was disabled.

This decision concerns local blueprint admission only. It does not authorize
a GitHub push.

## Verification of the local preview

The knowledge check reports zero errors and 22 pre-existing warnings. The
Lean-reference comparison reports 129 matching entries, 69 pre-existing
Markdown-only entries, no Lean-only entries, and no cross-reference mismatches.
Design lint retains its 15 pre-existing findings.

All 282 generated mathematical node pages were inspected programmatically:
every graph entry has a page, the configured project title is present, and
there are no unresolved Lean-source markers or emphasis tags within TeX.
The eight admitted mathematical bodies agree exactly with their previous
versions, and no Lean source has changed. Each of the eight entries retains
a dependency path to both main goals. The ABPTV graph contains six proved
entries, two formalized definitions, and 22 staged entries.

Browser verification was attempted with headless Microsoft Edge. The external
KaTeX assets failed to load over TLS; the check was stopped after 40 pages.
Consequently, complete browser-render verification is not claimed. This
limitation does not affect the verified statuses, references, unchanged
mathematical text, or dependency paths.
