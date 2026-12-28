---
agent: admission-referee
decision: admit
targets:
  - affine_group_schemes.real_points_topology
  - reductive_groups.central_isogeny_definition
  - unitary_shimura.cartan_involutions
  - unitary_shimura.smooth_locally_finite
  - unitary_shimura.harish_chandra_modules
---

# Further foundations for the ABPTV notation entry

This contribution continues the foundational notation entry before the lattice
lemma, as requested. All changes remain local for review.

## Reuse and the corrected survey

The existing upstream and Mathlib revisions remain those recorded in the
[first foundation record](abptv-notation-foundations-verification.md).
The deeper survey found `Mathlib.Geometry.Manifold.GroupLieAlgebra`:
`GroupLieAlgebra I G` is the actual tangent space at the identity, with its
Lie bracket constructed from left-invariant vector fields. The earlier
negative survey finding missed this file. No replacement Lie algebra of a
Lie group has been introduced.

All scheme carriers, group objects, real points, representations,
subrepresentations, intertwiners, tensor products, universal enveloping
algebras, and finite-generation conditions are the existing project or
Mathlib objects. The missing textbook predicates are stated literally.

## Completed constituents

| Source | Mathematical content |
|---|---|
| `AlgebraicGeometry/RealPoints.lean` | Regular-function topology on the existing real-points carrier, its universal continuity property, affine point separation and Hausdorffness, continuity of induced maps, continuous inversion and joint multiplication, and the topological-group property |
| `AlgebraicGroups/ReductiveGroups/CentralIsogeny.lean` | Central kernel on every test scheme, finite faithfully flat central isogenies, and the algebraic simple-connectedness condition for smooth geometrically connected groups |
| `RepresentationTheory/RealCoveringGroups/CartanInvolution.lean` | The semisimple Killing-form definition and the Lie-group definition using the actual differential, symmetry of the twisted Killing form, and involutivity of the actual differential |
| `RepresentationTheory/RealCoveringGroups/SmoothLocallyFinite.lean` | Smoothness on finite invariant subspaces, local finiteness, finite smooth compact-type multiplicities, and independence of smoothness and orbit differentiation from auxiliary norms and bases |
| `RepresentationTheory/RealCoveringGroups/HarishChandraModules.lean` | Full finite-kernel Harish-Chandra-module condition, actual differentials and complex covariance, and the ordinary enveloping-algebra action and finite generation |

### Real points

The topology is induced by regular-function evaluation into a product of
copies of the usual real field. It is opt-in. On affine group schemes the
evaluation map is injective and the topology is Hausdorff. Joint multiplication
is proved, not assumed: the proof uses Mathlib's existing Hopf-algebra
representation of affine group schemes, `Spec.mapMulEquiv`, finite tensor
sums, and the actual group-scheme isomorphism from `essImage_hopfSpec`.
No topology on the underlying Zariski space is substituted for this topology.

### Cartan involutions

The predicates retain their finite-dimensional real semisimple scope.
The group predicate uses the actual `mfderiv` of the actual smooth group
automorphism on `GroupLieAlgebra`, rather than an unrelated Lie equivalence.
No equivalence with the Lie-algebra predicate is claimed before proving
the general bracket-preservation theorem for the differential.

### Harish-Chandra modules

The full predicate includes compactness, Hausdorff finite-dimensional real
Lie-group models, smooth local finiteness, admissibility over smooth
irreducible compact types, the actual differential of the compact map,
covariance for every element of the complexified Lie algebra, and finite
generation over the ordinary universal enveloping algebra acting via the
given Lie representation. No topology is imposed on the full algebraic module.

The compact map has a finite kernel. Requiring injectivity would exclude
the actual compact covering group mapping to the linear group in ABPTV;
independent review caught and corrected that proposed restriction before
admission. The two-element-cover lemmas now prove this finite-kernel
condition for the original projection and its subgroup restriction.

Both the smoothness predicate and the actual orbit derivative are proved
independent of the auxiliary finite-dimensional norm and basis. The original
vector-space operations are retained. The real Lie action
`realLieAction` is exactly the restriction along $`X\mapsto1\otimes X`$ and
allows the previously checked invariant-form and unitarizability predicates
to be used directly.

## Reviews and compiler evidence

Independent reviews are recorded in
[the algebraic foundation review](abptv-algebraic-foundations-review-2026-11-01.md),
[the Cartan review](abptv-cartan-review-2026-11-01.md), and
[the Harish-Chandra review](abptv-harish-chandra-review-2026-11-01.md).

Each new source file compiled successfully without diagnostics to its normal
project `.olean` location. The algebraic-geometry and reductive-group umbrella
modules also compiled with the new imports. Public declarations were imported
and their elaborated signatures and axioms checked. The new declarations
use only `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` or
additional axiom occurs. The two covering finite-kernel corollaries also
compiled without diagnostics and have only those standard axioms.

The same 15 inherited design-lint findings remain, with none in a touched
file. The knowledge check has zero errors and the same 22 inherited/working-tree
warnings. The reference comparison reports 178 matching declarations, 69
inherited Markdown-only references, no Lean-only references, and no
cross-mismatches. The real-covering-groups umbrella also compiled with all
new imports.

## Admission decision

The referee accepts the independently reviewed constituents in their exact
stated scope. The real-points proposition is assigned `proved`; the four
definition entries are assigned `formalized`. They are admitted only after
the deterministic schema, generality, verification, review, and dependency
checks pass, in dependency order. As in the earlier admission, dry runs
precede native moves to the project's dotted topic directories.

The broad notation entry is excluded from this decision. Its remaining
algebraic and analytic constructions are listed explicitly below. No part
of this decision authorizes a commit or a push.

## Scope that remains open

These results do not yet complete the entire combined notation entry.
The following distinctions remain explicit:

1. The topology of actual real points is constructed; a compatible smooth
   manifold and Lie-group structure on those real points is not yet constructed.
2. The algebraic simple-connectedness condition is defined on actual group
   schemes; the geometrically simple, split, and Borel-subgroup constructions
   and their relation to the actual group still require development.
3. Cartan involutions are defined; existence, compactness and maximality of
   the fixed subgroup are separate theorems.
4. The full Harish-Chandra-module condition is defined for supplied actual
   Lie groups and actions; the particular ABPTV representations and their
   required properties are not supplied merely by this definition.
5. Unitary globalization, normalized principal series, the actual root-system
   comparison, and the main correspondences remain separate assertions.

Accordingly the broad `unitary_shimura.notation` entry is not given a partial
Lean witness for its full statement. No claim that an arbitrary algebraic
pair of actions is a Harish-Chandra module is made.

## Final local checks

All five constituents passed the deterministic admission checks and were
moved to their canonical dotted-topic directories. The aggregate compiler
check imported the algebraic-geometry, reductive-group, and real-covering-group
umbrellas together and checked the five principal interfaces successfully.
The updated real-points source was also recompiled after a formatting-only
adjustment that allowed the reference checker to recognize its topology's
existing blueprint marker.

All 289 generated mathematical node pages passed static formula, page,
project-title, and Lean-source-reference checks. Each of the five new entries
has a dependency path through the parent notation entry to both main targets.
The ABPTV topic contains 35 entries: seven proved, six formalized, and 22
staged. The real-points theorem and central-isogeny definitions have their
own algebraic-group topics.

The five new mathematical pages and the revised parent notation page were
also checked in the in-app browser. They rendered 30, 20, 25, 17, 32, and
59 formulas respectively, with zero KaTeX errors and zero browser console
errors. This browser check covers the changed pages; the all-page check
above was programmatic. The local preview was refreshed without deleting
its directory. No source has been committed or pushed.
