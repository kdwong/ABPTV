# Original Cartan image and nested-cover centre transport

Date: 2026-11-12

## Modules and exact assertions

- `OriginalCartanImageTransport.lean`: `range_comp_eq_original_center_image` transports a proved centre-image equality in torus coordinates through an injective original inclusion. The base equivalence is Mathlib's existing `MonoidHom.ofInjective`, not a new torus model. The restricted total group remains `C.preimage j.range`.
- `OriginalSplitCartanImageAssembly.lean`: `original_splitCartan_image_eq_center_image` applies the compact/positive assembly to the actual algebraic torus points and returns the full image in the original ambient group. It constructs the actual inclusion and its canonical image equivalence. Its compact premise is explicitly the transported-cover compact image, not an unexplained ambient compact equality.
- `NestedCartanCoverCenter.lean`: `exists_nested_preimage_equiv` identifies the nested compact restriction with the original inverse image of `M.map j` by forgetting nested subtype proofs. `map_center_nested_preimage_eq` proves equality of projected centres in the ambient group. `compact_center_image_of_ambient_equality` then pulls an ambient compact-image equality back to exactly the transported-cover premise used by the full wrapper.

Thus no equivalence of nested centres, or invariance of the projected centre, is assumed. The construction and bijectivity are proved. Identifying the original compact subgroup with `M.map j` still uses the separate endpoint/sign-map theorem, and the endpoint-based compact image itself remains a separate supplied proof.

## Verification

All three source files passed focused ordinary Lean compilation without diagnostics into the repaired isolated cache `lean/tmp/lemma63-root-comparison-lib`. No shared associated outputs were overwritten. The full actual wrapper required a 2.5-million-heartbeat elaboration budget; no mathematical assertion changed.

All five principal declarations retain the existing home node marker. No new mathematical definitions, custom axioms, or `sorry` were introduced. Design lint has 16 unrelated findings and none in these modules (`tmp/original-cartan-transport-design-lint.log`). Combined audit source: `lean/OriginalCartanTransportAudit.lean`; output: `tmp/original-cartan-transport-axioms.log`.

The coordinator owns final endpoint assembly, shared knowledge registration, aggregate checks and publication. No full project build or publication is claimed here.
Combined audit passed: all five principal theorems depend only on propext, Classical.choice and Quot.sound.
