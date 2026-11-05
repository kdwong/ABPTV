# Section 4: proof arrangement and preservation review

Date: 2026-11-02.

The owner requested a consistent Section 4 blueprint and an arrangement of the obtained results according to that proof. The [revised section catalogue](../nodes/RepresentationTheory.RealCoveringGroups/04_pseudospherical_principal_series/topics.md) now has three parts: one root-rotation theorem with ordered constituents, compact-type applications, and supplementary cocharacter construction.

## Mathematical scope

The main theorem retains all six original conclusions and the original split reductive hypotheses. Its former repeated proof discussions are consolidated into one proof conditional on three separately stated comparison assertions:

- `unitary_shimura.algebraic_cartan_lie_comparison`: the original algebraic torus, differentiated roots, and Cartan-form properties.
- `unitary_shimura.algebraic_coroot_differential`: equality of the original algebraic coroot differential and the canonical Lie coroot.
- `unitary_shimura.cartan_fixed_lie_structure`: compatible embedded Lie structures on the original compact subgroup and its covering preimage.

These assertions have status `staged` and no Lean witnesses. They express previously recorded gaps in the full theorem. The earlier almost-simple Section 1 assertions do not cover their full reductive scope. The existing derived Cartan-form implication can supply central radical once the positive-form comparison is established.

The selected argument uses the proved smooth integration theorem and the proved all-parameter diagonal comparison. The general diagonal-cocharacter existence assertion is retained as supplementary work and removed from the main theorem's prerequisites. The main theorem no longer depends on the subsequent pseudospherical-type definition. The linear pseudospherical-type theorem now explicitly records its use of the root-rotation theorem. The dependency graph is acyclic.

No admitted mathematical statement or proof was changed. The sign, integration, source-period, endpoint, and compact-subgroup results have one source each, placed at the step where they are used. Their catalogues explain which entries are constituent lemmas and which corollaries combine earlier conclusions. Compact-type definitions and later representation-theoretic goals follow the construction theorem.

## Existing mathematical foundations

The local Mathlib survey identifies the existing Cartan subalgebra and Killing-form developments, and `Algebra/Lie/Weights/RootSystem.lean`, including the canonical coroot and root system. The project already uses those constructions in its ambient normalization and derived-Cartan results. The new comparison assertions concern their identification with the original algebraic objects and subgroup structures; no replacement definition, new Lean declaration, or mathematical topic was introduced.

## Verification

| Examination | Result |
|---|---|
| Existing mathematical entries | All 347 identifiers retained; three proposed comparison entries added |
| Existing proof statuses and Lean references | Unchanged |
| Admitted mathematical bodies | All 67 unchanged |
| Admitted Section 4 entries | All 22 relocated files byte-for-byte unchanged |
| Main theorem | All six numbered conclusions unchanged |
| Section 4 counts | 17 proved results, 5 formalized definitions, 7 proposed entries |
| Source catalogue references | 192 checked; no broken reference |
| Structural check | 0 errors; 22 pre-existing warnings |
| Lean correspondence | 695 matched; 69 Markdown-only; 3 Lean-only; 0 cross-mismatches |
| Design lint | Identical to the preceding review; 15 pre-existing findings |
| Rendered local references | 13,780 references across 43 pages checked; no broken reference |
| Existing theorem addresses | All 347 retained |
| Earlier Section 4 group addresses | Six redirects verified in the browser |
| Mathematical rendering | Nine mathematical or catalogue pages; no reported issue |
| Visual examination | Section 4 overview and the comparison catalogue inspected |
| Repeated preparation | Identical generated pages |

No Lean source, declaration, or import was edited, so no new Lean build was performed for this editorial change. The original three unmatched cocharacter declarations and the existing structural warnings remain unchanged. This review verifies the rearrangement and its references; it does not certify the three proposed comparisons or complete the main theorem.

The records are in the enclosing project's `tmp` directory: `section-four-source-verification.json`, `section-four-site-verification.json`, and `section-four-browser-verification.json`. The checked reading copy is prepared for the existing local preview. The previous empty folders remain because automatic approval review rejected their removal with the stated reason “blocked by policy”; all mathematical files have been relocated.
