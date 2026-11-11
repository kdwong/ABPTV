# Root-rotation continuation: verification and scope

Date: 2026-11-01.

The full goal `unitary_shimura.root_rotation_structure` remains **staged**,
with no Lean witness and unchanged mathematical scope. This continuation
adds 46 checked principal declarations in seven modules. No commit or push
was performed. The branch remains `codex/abptv-blueprint`, at
`2e8b683b38c27d92af5d01ea4f700ac859ce4b59`.

## Proved constituents

| Module | Principal declarations | Mathematical content |
|---|---:|---|
| `RepresentationTheory/RealCoveringGroups/CoveringDifferential.lean` | 7 | Smooth cancellation for an injective differential; local diffeomorphism of the original finite-kernel covering homomorphism; bijectivity and bracket preservation of its actual differential; the resulting tangent Lie algebra equivalence. |
| `RepresentationTheory/RealCoveringGroups/ReductiveRootNormalization.lean` | 17 | Nonzero root spaces and all sl2 homomorphisms lie in the actual derived ideal; restriction of automorphisms; nondegenerate derived Killing form under central-radical and ideal-complement hypotheses; normalization and sign uniqueness in the original ambient algebra with a possibly nonzero center. |
| `RepresentationTheory/RealCoveringGroups/RankOneLiftedRotations.lean` | 5 | Smooth rank-one lifting from the original smooth-cover hypotheses; construction of the lifted rotation and its periods and square alternatives; exact order four for a nontrivial kernel square; normalized-rotation four-pi period and half-integral spectrum from a given integrating base homomorphism. |
| `RepresentationTheory/RealCoveringGroups/CartanFixedDifferential.lean` | 3 | Fixed one-parameter subgroups and the differential ranges of the actual fixed subgroup and its actual covering preimage. The covering-preimage result does not assume the desired range equality or an atlas on the ambient covering group. |
| `RepresentationTheory/RealCoveringGroups/ReductiveRootRotations.lean` | 1 | Simultaneous construction of the root Lie homomorphism and its actual covering-subgroup rotation, with coroot normalization, uniqueness, exponential formula, sign ambiguity, and endpoint inversion. The differential range is proved internally. |
| `AlgebraicGroups/Tori/CocharacterRealPoints.lean` | 5 | Actual real points of the existing multiplicative group scheme; determination of affine-target scheme morphisms and algebraic cocharacters by positive real values, including equality at minus one. |
| `AlgebraicGroups/Tori/CocharacterDifferential.lean` | 8 | Multiplicativity of the original real-point map from the existing represented group law; actual cocharacter real-point homomorphisms; equality of algebraic cocharacters from equality of their actual differentials, also from equality on the tangent vector one. |

All paths in this table are relative to `lean/LanglandsLean/`.

The new combined rotation theorem is
`Langlands.RealCoveringGroups.exists_reductiveRootRotation_with_sign_uniqueness`.
Its hypotheses concern the actual tangent Lie algebra, its actual derived
ideal and a specified splitting Cartan in that ideal. Central radical,
complete reducibility of the adjoint action, Cartan positivity on the
derived ideal, and the supplied Lie structure and smooth projection on the
original inverse-image fixed subgroup are explicit. The theorem does not
assume ambient Killing nondegeneracy, a normalized homomorphism, a curve,
or the differential-range conclusion.

The cocharacter comparison uses genuine algebraic cocharacters, the
original Yoneda group law and Mathlib's manifold on real units. The target
real-point carrier has a supplied Hausdorff Lie-group structure without
boundary, and smoothness of the actual cocharacter maps is explicit. No
algebraicity or canonical real-point smoothness theorem is inferred from a
differential identity.

## Remaining assertions of the full theorem

1. Derive the central-radical, complete-reducibility, derived-Cartan,
   positivity and compatible subgroup Lie hypotheses from the original
   split reductive algebraic group, and identify the original algebraic
   roots and coroots with these Lie-theoretic objects.
2. Construct the actual algebraic rank-one homomorphisms and their
   smooth real-point maps. The proved cocharacter differential theorem
   then supplies equality of the diagonal cocharacter and coroot once
   their actual differential identity is established; it does not
   construct either algebraic morphism.
3. Establish the endpoint identity at minus identity and membership in
   the original inverse image of M. Identify the constructed rotations
   with the algebraic rank-one rotations and assemble the existing
   covering, period, square and spectral results for the original root
   indices.

No new assumption or definition abbreviates these unproved conclusions.
In particular, the full node has no partial Lean witness. The source
references remain ABPTV (4.3), p. 710; (4.6)-(4.7), p. 711; and the spectral
paragraph on p. 712. Auxiliary background is explicitly distinguished from
numbered statements of ABPTV.

## Checks

Every new module compiled without diagnostics. All 46 principal
declarations were inspected with `#print axioms`; only `propext`,
`Classical.choice` and `Quot.sound` occur. The strongest full theorem types
were also inspected for unintended hypotheses. There are no `sorry`,
`admit` or new axiom declarations in these seven modules.

The actual `RealCoveringGroups` and `Tori` topic umbrellas were compiled
with their newly registered imports, and their `.olean` files were
regenerated. Both checks passed without diagnostics. A full `lake build`
was not run.

Final structural checks:

- Knowledge check: 0 errors, 22 inherited warnings.
- Reverse references: 602 matched, 69 inherited Markdown-only references,
  0 Lean-only references and 0 cross-mismatches.
- Design lint: 15 inherited findings in other modules; none in the seven
  new modules.

The focused logs are under `C:/Users/kayue/Desktop/ABPTV/tmp/`. The combined
check logs use the prefix `root-full-continuation-`. Additional detailed
records are the cocharacter, derived-normalization, fixed-differential and
independent reductive-rotation reviews dated 2026-11-01 in this directory.

The independent reviews found the new mathematical arguments aligned with
their explicit hypotheses. The original scheme objects, tangent brackets,
derived ideals, subgroup topologies and Ma covering definitions are
retained. Each new public construction has its blueprint statement and
ledger entry; all files remain below the 1000-line limit.

## Local blueprint

The fresh publication is
`C:/Users/kayue/Desktop/ABPTV/tmp/site-root-full-continuation-20261101`.
Its static verification checked 333 node pages, 698 HTML pages, 259081
local links, 671 Lean declaration links, 125 module links and 14311 TeX
spans, with zero issues and zero broken local links. All 26 checked paths
from 13 constituents pass through the full root theorem to both main
project targets. The 85 previously annotated source entries and the new
source paragraphs remain present.

The full root theorem is still staged, with no partial Lean witness.
RealCoveringGroups has 28 staged entries, 24 proved entries and 17
formalized definitions. The new fixed-differential and two cocharacter
nodes are linked to the main root-rotation goal.

The fresh pages were copied to the existing local preview directory.
HTTP checks confirmed that the full goal, combined rotation theorem,
fixed-differential theorem and cocharacter-differential theorem serve the
current local files with their correct status badges. The preview server
was started as a hidden background process at `http://127.0.0.1:8765`.
No browser rendering claim or remote GitHub source-link check is made.
The GitHub source URLs retain the repository's existing convention;
the new sources remain local until the user requests a push.
