# ABPTV: organization by paper section

Date: 2026-11-02.

The owner requested that the proved results be rearranged and placed in separate folders according to the sections of the paper. This review concerns that editorial reorganization. It does not constitute a new verification of the mathematical proofs.

## Arrangement

The [section catalogue](../nodes/RepresentationTheory.RealCoveringGroups/topics.md) distinguishes general prerequisites from Sections 1–14 of ABPTV. General Lie-group theory, representation theory, and the special linear group have separate prerequisite folders. Within Section 4, the six subdivisions are normalization and sign uniqueness; integration; covering lifts and periods; algebraic coroots; compact subgroups; and compact types. Section 13 likewise distinguishes Weyl operators, invariant forms, positivity, and the classical injection.

There are 78 relocated entries: 32 proved results, 17 formalized definitions, and 29 proposed entries. Proved and proposed entries retain their separate locations. Each assertion has one source; Sections 9 and 11 refer to the common petite-constituent assertion in Section 12. Shared algebraic-group results remain in their existing mathematical topics.

## Preservation of the mathematics

All 78 relocated entries are byte-for-byte identical to their earlier contents. Across the 347 mathematical entries, identifiers, dependencies, proof statuses, topic assignments, and Lean references are preserved. No Lean source, declaration, or import was changed by this reorganization. The conventions and design ledger now record that paper-section folders determine the order of exposition without introducing new mathematical topics.

One pre-existing classification error prevented the structural check: the proposed assertion `tori.general_linear_weight_cocharacter` used the unsupported kind `construction`. Its kind is now `theorem`, as appropriate for its existence assertion. Its statement and proposed status are unchanged.

The complete root-rotation assertion remains outstanding. Its constituent assertions retain their original hypotheses; the catalogues expressly distinguish these conditional results from the complete theorem.

## Verification

| Examination | Result |
|---|---|
| Relocated mathematical entries | 78, all with identical contents |
| Mathematical identifiers and dependencies | All 347 retained |
| Source catalogues and their references | 41 catalogues; 308 local references checked; no broken references |
| Structural check | 0 errors; the 22 existing warnings remain |
| Correspondence with Lean declarations | 695 matched; 69 Markdown-only; 3 Lean-only; 0 cross-mismatches |
| Design lint | The same 15 pre-existing findings; no new finding |
| Rendered section catalogues | 29 pages |
| Generated local references | 10,807 checked; no broken references |
| Previously published theorem addresses | All 345 retained |
| Repeated preparation of the reading copy | Identical result |
| Browser examination | Seven representative pages; no mathematical rendering errors |
| Visual examination | Main catalogue and Section 4 catalogue inspected |

The three unmatched Lean declarations concern the already proposed general-linear weight cocharacter. This reorganization does not admit that assertion or alter its existing proof work. The existing structural and design warnings likewise remain outside the editorial changes.

No new Lean build was required for these source relocations: the Lean files, declarations, and imports were unchanged. The generated reading copy was refreshed after the checks. The local preview opener also recognizes the new catalogue title.

The source-content, reference, and browser reports are retained in the enclosing project's `tmp` directory under the names `paper-organization-verification.json`, `paper-organization-site-verification.json`, and `paper-organization-browser-verification.json`.
