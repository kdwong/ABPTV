# ABPTV sources and the special-linear tangent Lie algebra

Date: 2026-11-01.

The source-attribution request is complete for the ABPTV blueprint: all 68 entries in `RepresentationTheory.RealCoveringGroups`, together with the 17 supporting entries used by this part of the project, contain a visible **Source in ABPTV** paragraph and a matching source locator. The full theorem `unitary_shimura.root_rotation_structure` remains **staged**. This record does not assert a proof of that theorem.

## Mathematical result proved

Let $`S=\mathrm{SL}_2(\mathbb R)`$ be Jiajun Ma's existing matrix group, with its original topology and the smooth structure already constructed in `Sl2LieGroup.lean`. The differential of the original inclusion $`S\to M_2(\mathbb R)`$ induces a Lie algebra isomorphism

$$
T_1S\simeq\mathfrak{sl}_2(\mathbb R).
$$

The target is Mathlib's existing trace-zero matrix Lie algebra. The source bracket is the bracket of the actual left-invariant vector fields of $`S`$. Preservation of this bracket is proved by differentiating the matrix inclusion and the global coordinate map, computing the left-invariant vector fields, and applying naturality of the vector-field bracket. No alternative Lie bracket is imposed on the source. The same isomorphism sends the derivative of the literal matrix rotation to $`J=E-F`$.

The proof occupies `Sl2TangentSpace.lean` and `Sl2LieAlgebra.lean`, under `lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/`. The ten principal declarations have matching references in the separate proved entry `unitary_shimura.sl2_tangent_matrix`. The two files are imported by the RealCoveringGroups umbrella module.

The ledger records the actual inclusion differential before its coordinate formula. The coordinate formula is a theorem about that differential; it does not replace the differential's definition. Existing matrix groups, tangent spaces, trace-zero matrices, and Lie brackets are reused.

## Assertions still unproved

The full root-rotation theorem retains its original hypotheses and conclusions. In particular, it does not assume a normalized root family, the required integrated maps, or the desired source period. The following assertions remain to be proved:

1. Existence of the connected rank-one double cover with a compatible smooth covering structure.
2. Integration of the normalized root Lie algebra homomorphisms into the required rank-one group homomorphisms.
3. Comparison with the algebraic coroot at $`-1`$, and hence membership of the prescribed endpoint in $`\widetilde M`$.
4. The structural comparisons passing from the proved semisimple Cartan hypotheses to the full reductive setting.

The positive diagonal one-parameter subgroup alone does not establish the coroot comparison at $`-1`$. This distinction remains explicit in the full theorem entry. The full entry has no Lean witness and no completed verification fields.

## Source attribution

The references were checked against the supplied `ABPTV.pdf`, using its printed pagination, 701--751. Numbered results, finite-group specializations, composite theorem goals, and auxiliary results are distinguished explicitly. No auxiliary result is represented as a separately numbered ABPTV theorem.

For the full root-rotation theorem, the attribution distinguishes equation (4.3) and the integration discussion on page 710, equations (4.6)--(4.7) and the rotation discussion on page 711, and the spectral paragraph preceding Remark 4.10 on page 712. The reference to Vogan, Section 4.3.6, is reported as ABPTV's reference.

The supporting entries retain their original references. In particular, pages 28 and 30 in the relevant algebraic-group entries refer to the MIT notes, not to ABPTV. Proposition 5.2 is cited on pages 716--718, and Lemma 13.13 on page 739.

## Verification

The following checks completed successfully in this working tree:

| Check | Result |
|---|---|
| Lean 4.33 compilation of `Sl2TangentSpace.lean` | Exit 0, no diagnostics |
| Lean 4.33 compilation of `Sl2LieAlgebra.lean` | Exit 0, no diagnostics |
| Lean 4.33 compilation of the RealCoveringGroups umbrella | Exit 0, no diagnostics |
| Axiom inspection of all ten principal declarations | Only `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` or additional axioms |
| Search of both new files for `sorry`, `admit`, and `axiom` | No matches |
| Source coverage | All 68 ABPTV entries and 17 supporting entries covered |
| Knowledge structural and mathematical checks | 0 errors; 22 inherited warnings |
| Reverse Lean references | 493 matching, 69 Markdown-only, 0 Lean-only, 0 cross-mismatches |
| Design lint | 15 inherited findings elsewhere; none in the new files |
| Published-page and local-link checks | 330 node pages, 695 HTML pages, 257935 local links, 562 Lean references, 111 module references, and 13396 mathematical spans; 0 issues and 0 broken local links |
| Dependency paths | All 16 checked paths from eight constituents through the full theorem to the two principal targets exist |
| Whitespace check | `git diff --check` passed |

The inherited structural warnings concern 21 pre-existing unfinished Lean references elsewhere and the dirty working tree. The inherited design findings concern algebraic-geometry and algebraic-group files outside the two new modules. This record does not claim that these unrelated issues were corrected. No full `lake build` was run; the checks above are the focused compilation checks used for this formalization pass.

The local preview at port 8765 was republished. Browser inspection verified the new theorem's proved status, the displayed statement and expanded proof, all ten declaration references, its source paragraph, and its dependency on the full root-rotation theorem. The graph contains 74 nodes and 197 edges in this topic view, including the new theorem's three incoming edges and its outgoing edge to the full theorem. The full theorem page visibly retains staged status, its assertion-by-assertion source table, and the four unresolved assertions. The Proposition 2.2 entry visibly identifies its finite-group scope. No mathematical rendering errors were detected on the inspected pages.

The published declaration links follow the repository's existing GitHub-link convention. They are not evidence that these local changes have been pushed; the new files are available in the local checkout.

This was a local verification pass, not an independent reviewer assessment. No commit or push was made. The branch remains `codex/abptv-blueprint`, with HEAD `2e8b683b38c27d92af5d01ea4f700ac859ce4b59`.
