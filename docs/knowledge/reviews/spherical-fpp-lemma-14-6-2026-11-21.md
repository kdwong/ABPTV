# Spherical FPP and ABPTV Lemma 14.6

> **Superseded status and hypotheses.** This historical report records earlier conditional checks. Its claims of completion under the agreed admissions, and any independent admission of (13.9) or the original rank-one comparison, are withdrawn. The current metaplectic and theta conclusions are certified by the 22 November reports; the original all-type spherical and orthogonal arguments retain their separately stated unfinished status.


Final joint verification succeeded on 21 November 2026. The fixed inventory
contains thirteen verified proof tasks and zero remaining tasks. All forty-four
focused source checks succeeded: forty local proof files and four project
prerequisites. The final numerical record is
`lean/tmp/lemma146/verification.json`.

## Mathematical conclusions

Let $G$ be a split real linear group in the paper's ordinary spherical
setting. For every real dominant original inducing parameter $\nu$,

$$
\langle\nu,\alpha^\vee\rangle>1
\quad\text{for some simple root }\alpha
\quad\Longrightarrow\quad
J_G(\nu)\text{ is not unitarizable}.
$$

The quantifier concerns simple coroots in the chosen dominant chamber.
The proof is uniform over all finite reduced crystallographic types,
including the exceptional types and unequal root lengths. The original
inducing-parameter space may contain central directions: the coroot map
from the derived split Cartan to that original space is retained.

For the full group $O(n+1,n)$, let exactly the first $m\geq1$ coordinates
of $\nu\in\mathbb C^n$ be real and suppose that
$\nu_1\geq\cdots\geq\nu_m\geq0$. The orthogonal conclusion is

$$
\nu_m>\tfrac12
\quad\text{or}\quad
\nu_i-\nu_{i+1}>1\text{ for some }1\leq i<m
\quad\Longrightarrow\quad
J_{O(n+1,n)}(\nu)\text{ is not unitarizable}.
$$

This is Lemma 14.6, including nonreal parameters. Unitarity also gives
the weak bound $\nu_1\leq n-\tfrac12$. Equality is permitted by this
necessary condition. The full orthogonal group is the existing
isometry subgroup of its real symmetric bilinear form; negating that
form leaves the group unchanged and gives the signature convention
$O(n,n+1)$ used in the question. The identity component is not substituted
for the full group.

The formal unitarity predicate is the existing
`SphericalPrincipalSeriesUnitarizable`, concerning the distinguished
irreducible spherical constituent of the original normalized principal
series. It is not a newly defined unitarity predicate for matrices or
for a replacement representation.

## Precisely retained admissions

The owner expressly authorized the real-parameter reduction in Section 8
and the needed standard-intertwiner results in Section 13.

| Paper result | Exact use |
| --- | --- |
| (8.3)(a)--(b) | Unitarity passes from the original complex-parameter representation to the imaginary-parameter Levi and its real semisimple factors. |
| Theorem 13.10 | Original unitarity implies the longest-element opposition condition and nonnegativity of the normalized long compact-multiplicity form. |
| (13.9) | The original long form is Hermitian at a real opposing parameter. Equation (13.6) is the corresponding reflection-matrix identity. |
| (13.12), with the reduced-word parameters of (13.3) | The original long standard operator factors into the prescribed ordered simple operators. |
| Lemma 13.13 and (13.15)(a) | At compact weights $0,\pm2$, the normalized simple operator has scalars $1,(1-z)/(1+z)$. Its original compact-picture restriction is retained. |

These facts are explicit hypotheses of the principal declarations. FPP and
Lemma 14.6 are conclusions, not admissions. Every original rank-one
comparison is required only at a nonnegative real argument. The positivity
of the relevant reduced-word coroot arguments is proved; no value of a
full adjoint intertwiner at a negative pole is specified.

The hypothesis `h8` in the orthogonal declaration is (8.3)(a)--(b)
specialized to the real type-$B_m$ factor. It asserts the existence of
a unitary original spherical factor with real parameter and the inherited
real coordinates. It contains no coordinate bound or FPP assertion.
The particular root factor and its coroot normalization are proved as
described below.

## Original representations and root geometry

The following comparisons were checked separately before the principal
deductions.

1. The Killing form embeds the actual complex Cartan into the existing
   compact multiplicity space
   $\operatorname{Hom}_M(\mathfrak g_{s,\mathbb C},\mathbb C)$.
   The embedding is injective, has its literal Killing-form values, and
   intertwines the contravariant normalizer action.
2. Centralization of the original split torus fixes its tangent Cartan;
   scalar extension gives the corresponding complex assertion. The
   underlying split-group geometry is the geometry already provided by
   `exists_original_splitLinear_root_data` and
   `exists_original_geometric_spherical_root_data`.
3. The restricted Killing identification intertwines the actual root
   and coroot reflections. Its complexification identifies the original
   real parameter representation with the actual complex Cartan.
4. Orthonormal coordinates are constructed for the pullback of the
   original multiplicity inner product. Positivity of the original form
   therefore passes to the literal Cartan matrix.
5. For an actual root triple, $D=\tfrac12\operatorname{ad}(E-F)$ satisfies
   $D^2H=-\alpha(H)H_\alpha/2$ and $D^3H=-DH$ on the Cartan.
   These identities and the three admitted scalars give the normalized
   factor $(I+zs_\alpha)/(1+z)$. The entire adjoint representation is
   not assumed petite.
6. The longest element, opposition, complementary Levi, reduced words,
   inversion roots, and positive integral coroot coefficients are
   constructed from the actual finite root system. The argument uses
   no classification by Dynkin type.
7. The constant-rank assertion concerns the restricted Cartan matrices.
   Their outside-Levi factors are invertible. No constancy of the rank
   of the full adjoint intertwiner is asserted.
8. The imaginary centralizer root set splits as the full type-$B_m$
   root set on the zero-imaginary coordinates and roots on the
   complementary coordinates. No centralizer root has mixed support.
   The existing `root_imaginaryParameterElement_eq_zero_iff` identifies
   this root vanishing condition with vanishing of the imaginary
   parameter on the corresponding coroot, using the actual Killing form.
9. The actual type-$B_m$ Cartan matrix and simple-root basis give the
   coroot pairings $\nu_i-\nu_{i+1}$ and $2\nu_m$, including rank one.
   The existing `exists_rootSetB_of_typeB_pairedRootWeights` supplies
   the coordinate-root-set certificate for the project's original
   odd-orthogonal matrix-Cartan comparison.

The general contradiction deforms in the sum of the fundamental weights
at all violated simple coroots. Opposition preserves this sum. All
outside-Levi reflection factors are invertible and tend to their Weyl
reflections. The fixed Levi factor fixes the deformation vector, whereas
the limiting long operator sends it to its negative. Constancy of
the rank of a continuous Hermitian family then contradicts initial
nonnegativity. Singular long forms at reducibility parameters are
included.

## Principal declarations and evidence

All paths below are relative to `lean/tmp/lemma146`.

| Declaration | File |
| --- | --- |
| `sphericalFPP_split_linear` | `SplitLinearFPP.lean` |
| `lemma146_original_orthogonal` | `Lemma146Original.lean` |
| `lemma146_first_real_coordinate_le` | `Lemma146Original.lean` |
| `exists_original_cartan_coordinates` | `OriginalCartanCoordinates.lean` |
| `original_cartan_rank_one_of_section13` | `OriginalCartanRankOne.lean` |
| `canonical_cartan_fpp_obstruction` | `CanonicalFPP.lean` |
| `nonneg_coroot_argument_of_reduced_product` | `ReducedWordDomain.lean` |
| `typeB_imaginary_centralizer_root_decomposition` | `ImaginaryTypeB.lean` |
| `exists_typeB_simple_coroot_pairings` | `TypeBCoroots.lean` |
| `exists_original_typeB_simple_coroot_pairings` | `OriginalTypeBCoroots.lean` |

The mathematical exposition is `draft.tex`. The initial draft and its
earlier snapshots are retained separately. The fixed thirteen-task
inventory is `tasks.json`; `checks.json` records the commands, source
digests, outcomes, and axiom reports. `Complete.lean` checks the principal
conclusions together. `audit.py` compares every current local proof
file with its completed record and produces `verification.json`.

The checks use Lean 4.33.0. The accepted paper results remain hypotheses.
All seventy axiom reports contain only the standard logical axioms
`propext`, `Classical.choice`, and `Quot.sound`. No additional axiom,
`sorryAx`, or unfinished proof occurs in the checked deductions.
The final comparison with the current source files succeeded, and the
combined verification followed every constituent check.

## Scope of the verification and project review

The initial deliverable was a formalized draft and its verification.
The owner subsequently requested updating the project status. The thirty-two
required proof modules have therefore been placed under
`lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/SphericalFPP`.
Their mathematical statements and proofs are unchanged; the imports and
declaration-level mathematical references use their permanent locations.
The default project imports include `Lemma146Original` and
`OriginalTypeBCoroots`, and hence the general FPP theorem and every required
supporting module.

The new mathematical entries `spherical_fpp` and `orthogonal_spherical_bound`
record the exact statements and assumptions. Section 14, the admissions
record, and the offline report now classify Lemma 14.6 as
“Proved in Lean (with admitted result)”. The theorem is not added to the
admissions. The existing Theorem 14.2 deduction retains its own Fact 0
hypotheses; no further conclusion of Section 14 follows merely from this
status update.

The original completed verification is retained. After the owner questioned
repeated verification, the additional compilation of relocated files was
stopped: the mathematical statements and proofs had not changed. Twenty-five
additional successful checks are retained in
`lean/tmp/lemma146/permanent-checks.json`; no completion of a second full
verification is claimed. The comparison with the original checks verifies
that all thirty-two permanent mathematical statements and proofs agree
literally with the checked drafts after removing imports, comments, and
diagnostic commands. The changed mathematical references are checked
separately, and the results are retained in
`lean/tmp/lemma146/publication/status-update-verification.json`.
The 49 relevant status, progress, and proof-section tests passed. The offline
progress page is updated. The complete blueprint refresh retained its
previous preview because concurrent source edits prevented a stable copy;
no successful complete refresh is claimed. No commit, remote publication,
or certification of every theorem in the project is claimed.

The design review checks the original definitions, faithful root and
representation comparisons, exact hypotheses, ordinary domains,
component groups, reducibility parameters, and weak endpoints.
`scripts/lint_design.py` reports 50 findings in existing, untouched
published files; none names this draft collection or a file changed
by this work. No unrelated finding has been altered. Some harmless
unused-section-variable warnings remain in supporting declarations.

The joint verification and the comparison with all current proof sources
both succeeded. All thirteen requested proof tasks are verified, with
zero remaining tasks, relative to the precisely retained admissions above.
