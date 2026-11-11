# Division of the root-rotation statement

Date: 2026-11-02.

The former statement entitled “Existence, sign uniqueness, and periods of normalized root rotations” has been divided into four results. The two construction theorems have separate statements, conditional proofs, and completion criteria. The period and spectral results retain their existing proved statements.

| Result | Source entry | Status |
|---|---|---|
| I. Root homomorphisms and the algebraic coroot identity | `unitary_shimura.algebraic_root_homomorphisms` | Outstanding; requires Comparisons A1.1 and A1.2. |
| II. Compact root rotations and sign uniqueness | `unitary_shimura.compact_root_rotation_construction` | Outstanding; uses I, Comparison A1.3, and the algebraic-root comparison for signs. |
| III. Periods and endpoint squares | `unitary_shimura.integrated_root_rotation_periods` | Already proved under its stated hypotheses. |
| IV. Spectral corollary | `unitary_shimura.periodic_compact_spectrum` | Already proved for a smooth periodic one-parameter subgroup. |

The original algebraic group, torus, coroots, Cartan involution, and smooth double cover remain the starting objects. The application of III and IV to every algebraic root still requires I and II. No unconditional construction theorem has been declared proved in this revision.

## Preservation of the conclusions

The former assertions 1 and 2 constitute I: normalization, unique smooth integration, the all-parameter diagonal coroot identity, and unique smooth lifting. The former assertions 3 and 4 constitute II: the original compact subgroup structures, compact one-parameter subgroup, exponential identity, endpoint membership, and equality or reversal under a change of normalization. Assertion 5 follows from III, including the metaplectic square and exact order four. Assertion 6 follows from IV. The nonmetaplectic assertion remains square one, without an assertion of exact order two.

Theorem I uses the existing smooth lifting theorem directly. It does not require the period conclusions of III. General III and IV remain independently proved statements for supplied maps and curves. This distinguishes their proof from their later application to the constructed root rotations.

The general diagonal-cocharacter existence assertion remains supplementary. It is not a further prerequisite for I, which starts with the original algebraic coroot.

## Arrangement and references

The permanent entry `unitary_shimura.root_rotation_structure` is retained as a mathematical overview, with `kind: topic`. It contains no additional theorem to prove. The single-target `proof-plan` classification is unsuitable for an overview of four distinct results. Existing addresses remain unchanged.

The Section 4 and root-rotation catalogues now lead with the four results and assign each group of supporting lemmas to the result it supports. The labels I–IV designate results; A1–A7 designate the existing groups of comparisons and lemmas. The three later representation-theoretic goals now cite the required construction, period, and spectral statements directly rather than treating the overview as a theorem.

All existing mathematical definitions and proofs are preserved. Two admitted entries have editorial cross-reference labels changed from the former theorem goal to the root-rotation results. Their definitions, conclusions, proof statuses, and Lean correspondences remain unchanged. The existing period and spectral entries are unchanged in full.

## Verification

- All 350 preceding entries are retained; exactly two construction goals are added.
- All preceding proof statuses and Lean correspondences are preserved.
- The 67 admitted real-covering-group texts are unchanged apart from the two editorial reference labels described above.
- All 204 source catalogue references resolve.
- The structural check reports no errors; its 22 preceding warnings remain.
- The Lean correspondence check reports 695 matches, 69 Markdown-only references, three Lean-only declarations, and no cross-mismatch.
- The design check retains the 15 preceding findings. No Lean source, declaration, or import is changed by this revision; no new Lean build is required for the rearrangement.
- The rendered catalogues and mathematical statements have 15,294 local references checked across 47 pages, with no broken reference. Eight catalogue or mathematical pages have no reported mathematical rendering issue. The earlier six Section 4 group addresses continue to redirect to their corresponding groups.
- Visual examination of the overview identified a table-reference formatting error. The four table references were corrected, and the final overview is checked for unresolved references.

Detailed records are retained in the enclosing project's `tmp` directory as `root-split-source-verification.json`, `root-split-site-verification.json`, and `root-split-browser-verification.json`. These checks establish preservation and presentation of the material; they do not prove Comparisons A1.1–A1.3 or complete Theorems I and II.
