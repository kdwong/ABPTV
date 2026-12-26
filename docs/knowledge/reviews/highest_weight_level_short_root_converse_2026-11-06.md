# Highest-weight level: uniqueness of the compact short coroot, 6 November 2026

## Established assertions

Let $`\mathfrak b`$ be an invariant Cartan subalgebra of a complex
semisimple Lie algebra, and let $`\theta`$ be the involution. Suppose
that $`u,v`$ are orthogonal roots, that $`u+v=2\beta`$, and that
both roots have twice the squared length of $`\beta`$. If $`\beta`$
is compact imaginary and $`u`$ is noncompact imaginary, every compact
root of the short length in the plane has coroot
$`\beta^\vee`$ or $`-\beta^\vee`$.

The proof uses the root $`\gamma=s_v\beta=(u-v)/2`$. A normalized
root triple for $`\beta`$, applied to a nonzero vector in the
$`u`$-root space, gives a nonzero vector in the $`\gamma`$-root
space that is negated by $`\theta`$. Thus $`\gamma`$ and
$`-\gamma`$ are noncompact. The squared-length calculation restricts
all roots of the short length in the plane to
$`\lbrace\beta,-\beta,\gamma,-\gamma\rbrace`$.

The real split-Cartan coordinate assertion is also established. If
$`\ell(j)=2\ell(\alpha)`$ for every member of a finite family
$`S`$, and

$$
\alpha=\sum_{j\in S}\frac{\langle\alpha,j^\vee\rangle}{2}j,
$$

then two distinct members $`u,v\in S`$ and signs
$`r,s\in\lbrace1,-1\rbrace`$ satisfy $`\alpha=(ru+sv)/2`$.
The assumed expansion is retained; it is not asserted for an arbitrary
family.

Neither assertion requires irreducibility or exclusion of type $`G_2`$.
This does not remove the `IsNotG2` hypothesis from the previously established
normalized short-string and Cayley-coroot construction results.

## Declarations

The following six assertions are incorporated into the existing modules:

- `eq_zero_of_rootSpace_coroot_value_four`,
  `opposite_root_is_compact_of_imaginary_compact`, and
  `noncompact_imaginary_root_of_compact_short_and_noncompact_long`
  in `CayleyCartanRoot.lean`;
- `exists_signs_of_half_length_in_orthogonal_root_plane` and
  `compact_short_coroot_eq_or_eq_neg_in_orthogonal_root_plane`
  in `ShortRootRankTwo.lean`;
- `exists_two_signed_root_coordinates_of_double_rootLength`
  in `SimultaneousCayleyCartan.lean`.

Each declaration has its statement in
`unitary_shimura.highest_weight_spectral_comparison`. All preceding
declarations in these three modules were preserved verbatim, as confirmed
against the saved source copies of 6 November.

## Verification

All six individual proofs were accepted with only `propext`,
`Classical.choice`, and `Quot.sound`. The revised source modules
`CayleyCartanRoot`, `ShortRootRankTwo`, and `SimultaneousCayleyCartan`
were accepted in the separate library at
`C:/Users/kayue/Desktop/ABPTV/tmp/highest-weight-lean-lib`.
The dependent source modules `CompactShortRootPlane`, `CompactShortCoroot`,
and `ImaginaryCorootConjugacy` were also accepted.

The source-check records are
`tmp/highest-weight-short-converse-sources-check-20261106.log`,
`tmp/highest-weight-short-plane-converse-dependents-20261106.log`, and
`tmp/highest-weight-two-coordinates-source-20261106.log`.
All temporary paths in this record are relative to
`C:/Users/kayue/Desktop/ABPTV`.

The combined report is `tmp/HighestWeightShortConverseAxioms.lean`.
It includes the six new declarations and the preceding compact-coroot and
compact identity-component conjugacy results. All eight declarations were
accepted with only `propext`, `Classical.choice`, and `Quot.sound`, without
`sorryAx`. Its output is recorded in
`tmp/highest-weight-short-converse-final-axioms-20261106.log`.

The knowledge check reports zero errors and 28 warnings. The warning
messages agree with the preceding recorded set; none was added by these
changes. The two earlier unresolved Harish--Chandra references were resolved
by intervening work. The reverse-reference check reports 1619 matching
references, 76 Markdown-only references, five Lean-only references, and no
cross-mismatch. These totals include other intervening work.

The final separate preview is
`tmp/highest-weight-short-converse-preview-20261106-final`. The supporting
entry and staged characterization render with 930 and 310 mathematical
expressions, respectively, without mathematical rendering errors or reported
rendering issues. The displayed uniqueness proposition, coordinate corollary,
and their proofs were inspected. The report is
`tmp/highest-weight-short-converse-final-render-20261106.json`.

No full project build, commit, or remote publication is asserted by this
record. The dated progress entry and local offline page were updated while
retaining the earlier publication information.

## Remaining assertions

The original highest-weight characterization remains staged. The new
uniqueness assertion concerns a prescribed plane containing a compact
half-sum. The preceding Cayley construction produces a compact coroot by a
signed half-sum; applying the uniqueness assertion to every prescribed
compact short coroot still requires identification of the two planes and
their supporting roots. The two-coordinate assertion supplies the supporting
members once the imaginary-root coordinate expansion and the all-long
family hypotheses have been established.

The required families must still be obtained in all nonexceptional
irreducible components, with conjugacy to arbitrary prescribed fundamental
Cartans. The noncompact short-root cases in odd-rank type $`B`$ and type
$`G_2`$ remain. The componentwise reductive reduction, the original central
double cover, and the actual highest-weight application also remain.
The existing group rotation assumes a faithful smooth real matrix
representation and therefore does not directly supply the assertion for a
nonlinear covering group.
