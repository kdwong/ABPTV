# Root-rotation proof organization and checked constituents

Date: 2026-11-01.

The full entry `unitary_shimura.root_rotation_structure` remains staged, with no Lean witness for the full statement. Its mathematical argument now follows ABPTV (4.3), p. 710; (4.6)--(4.7), p. 711; and the spectral paragraph preceding Remark 4.10, p. 712. The six-step table distinguishes proved implications from the remaining algebraic and smooth-structure comparisons. The full written proof states its classical foundational theorems explicitly.

Definition 4.1 permits a general connected split reductive algebraic group and a trivial double cover. The full theorem retains that scope. The semisimple specialization is not substituted for it. The nonmetaplectic square is one; exact order two is not asserted in this generality.

## New checked results

Five modules provide 63 principal declarations:

| Module | Principal declarations | Mathematical content |
|---|---:|---|
| `SemisimpleRootRotations` | 1 | Constructs the normalized homomorphism and compact rotation from explicit semisimple Cartan hypotheses; proves uniqueness, sign comparison, the canonical Lie coroot identity, and the exponential formula. |
| `RootHomomorphismIntegration` | 9 | Derives the rotation differential from a given smooth rank-one homomorphism, compares entire normalized curves, identifies the projected endpoint with the image of minus identity, and reduces endpoint membership to that image. |
| `RankOneCoverConstruction` | 35 | Proves the actual Iwasawa homeomorphism, constructs the universal covering topological group, identifies its central kernel, and constructs the connected double cover as the quotient by the four-pi rotation subgroup. |
| `CoveringLieGroup` | 16 | Constructs a compatible smooth atlas on the original covering space, proves the original operations smooth and the projection locally diffeomorphic, and proves smoothness and the projected derivative of the lifted rotation. |
| `RankOneCoverHomomorphism` | 2 | Constructs the unique continuous lift of any given continuous rank-one homomorphism; proves smoothness under the explicit local-diffeomorphism condition on the target projection. |

The original matrix special linear group, its topology, Ma's `AlgebraicDoubleCover`, Mathlib's covering maps, quotient groups, tangent spaces, and manifold derivatives are retained. The universal covering group law is constructed by lifting multiplication and inversion and proving the group laws by uniqueness of lifts. No desired covering group or group axioms are assumed. The four-pi quotient has exactly two kernel elements, and nontriviality of its distinguished element is proved.

The atlas on the cover uses local inverses of the actual projection composed with the existing special-linear chart. Its transitions are identities on their overlap domains. The criterion for smoothness into the cover retains continuity, and hence does not permit discontinuous changes of sheet.

These results extend the existing sign, Iwasawa, connected-cover, period-comparison, and factorization entries. No additional blueprint node was created. The human catalogue groups all 40 existing admitted entries by their mathematical role. The dependency graph retains the paths from these constituents to the full theorem and the principal ABPTV targets.

## Remaining assertions

The connected smooth source-cover existence obligation is closed. The remaining work includes:

1. The algebraic root homomorphism for the given reductive group, with its full diagonal cocharacter identity, including the value at minus one.
2. The algebraic-to-analytic and derived-Lie-algebra comparisons that establish the normalized-root hypotheses in the full reductive setting, including the compact differential-range comparison.
3. Local diffeomorphism of the target covering projection for its separately prescribed smooth structure. The source projection has this property by construction; the smooth lifting theorem still states the target condition explicitly.

The given base homomorphism in the new lifting theorem is not an existence proof for the algebraic root homomorphism. The Lie coroot identity alone does not prove the algebraic coroot identity on the negative component of the real diagonal torus.

## Verification

All five modules compiled successfully with Lean 4.33 and no diagnostics. The RealCoveringGroups umbrella, including the five new modules, compiled successfully. Inspection of all 63 principal declarations found only `propext`, `Classical.choice`, and `Quot.sound`; no proof placeholders or additional axioms occur. The closed types of the covering and lifting declarations were inspected to exclude unintended parameters.

The knowledge checks report zero errors and the same 22 inherited warnings. The reverse-reference check reports 556 matching references, 69 inherited Markdown-only references, zero Lean-only references, and zero cross-mismatches. Design lint reports the same 15 inherited findings outside these new files. The whitespace check passes. No full `lake build` is claimed.

The statement-to-proof comparisons and the covering constructions were separately reviewed. The finite-kernel and compact differential-range hypotheses of the semisimple theorem remain explicit. The target local-diffeomorphism hypothesis of smooth lifting remains explicit.

The published-page check examined 330 node pages, 695 HTML pages, 257939 local links, 625 Lean references, 117 module references, and 13857 mathematical spans, with zero issues and zero broken local links. All 16 checked dependency paths through the full theorem to the two principal ABPTV targets remain present. The full entry retains staged status and has no partial Lean witness attached to it. All 85 ABPTV source-attribution paragraphs remain present.

Browser inspection of the served pages confirmed the proved smooth-cover construction, both lifting theorems, the six-step proof table, and the full theorem's staged status and remaining assertions. No mathematical rendering errors appeared on these inspected pages. The temporary inspection tab was closed; the user's tabs were preserved.

The local preview is republished after these checks. All changes remain local: no commit or push was made. The branch is `codex/abptv-blueprint`, with HEAD `2e8b683b38c27d92af5d01ea4f700ac859ce4b59`.
