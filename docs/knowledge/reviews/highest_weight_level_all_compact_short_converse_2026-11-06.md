# Highest-weight level: the converse for every compact short coroot, 6 November 2026

## Established assertion and scope

The entry `unitary_shimura.compact_short_coroot_of_cayley` now proves the
converse for every compact imaginary strictly short root at the prescribed
Cayley Cartan of a supplied strongly orthogonal family of maximal-length
roots. The split root system is irreducible and not of type \(G_2\).
The real Lie algebra is semisimple, and the real Lie group admits the
faithful smooth finite-dimensional real matrix representation required by
the compact rotation theorem. The normalized homomorphisms and all three
Cayley conditions are retained.

For each such prescribed root \(\delta\), the theorem supplies a split
root \(\alpha\) of the same canonical squared length and an element
\(k\) of the compact identity component satisfying
\[
\delta^\vee=\operatorname{Ad}(k)(iZ_\alpha)
\quad\text{or}\quad
\delta^\vee=-\operatorname{Ad}(k)(iZ_\alpha).
\]
Strict shortness means that some root at that Cartan has greater squared
length. The proof derives the two supporting long roots and the required
coroot plane from the imaginary-root coordinate expansion.

In particular, the conclusion quantifies over every prescribed compact
short root at this Cartan. Existence of the supplied family in each required
type, and comparison at an arbitrary prescribed fundamental Cartan, are
separate assertions.

## Mathematical reductions

The canonical polarization identifies the span of two roots with the span
of their coroots. Consequently two compact roots of the short length whose
coroots lie in the plane of two orthogonal noncompact long coroots have
equal or opposite coroots. Applied to the normalized bracket construction,
this identifies every prescribed compact coroot in that plane with
\(i[Z_\gamma,Z_\alpha]/2\), up to sign.

For the full converse at the supplied Cayley Cartan, the imaginary-root
criterion gives a real split root \(\xi\) with
\[
\xi=\sum_{j\in S}\frac{\langle\xi,j^\vee\rangle}{2}j.
\]
The family is nonempty because \(\xi\ne0\). Irreducibility and exclusion
of \(G_2\) make every greater squared root length exactly twice
\(\ell(\xi)\). Maximality of every selected root therefore permits the
two-coordinate theorem to be applied. Reflections in the supporting ends
give a root \(\alpha=(u+v)/2\) of the same length. The polarization and
the coroot correspondence place \(\delta^\vee\) in the span of
\(iZ_u,iZ_v\), where the prescribed-plane comparison applies.

The public `imaginary_root_coordinates_of_cayley` statement reuses the
previously established coordinate criterion for the given automorphism.
The existing private theorem and all earlier public statements and
docstrings were retained.

## Incorporated declarations

- `root_plane_of_coroot_plane`, `root_plane_iff_coroot_plane`,
  `compact_short_coroot_eq_or_eq_neg_of_common_long_coroot_plane`,
  `exists_root_half_sum_of_signed_half_sum`, and
  `rootLength_eq_two_mul_of_lt_of_isNotG2` in `ShortRootRankTwo.lean`;
- `imaginary_root_coordinates_of_cayley` in `SimultaneousCayleyCartan.lean`;
- `compact_short_coroot_eq_or_eq_neg_half_bracket_of_normalized_cayley`
  in `CompactShortCoroot.lean`;
- `exists_compactIdentity_conjugates_prescribed_compact_short_coroot_of_cayley_plane`
  and `exists_compactIdentity_conjugates_compact_short_coroot_of_cayley`
  in `ImaginaryCorootConjugacy.lean`.

The first six declarations belong to the spectral-comparison entry. The
last three belong to the compact-coroot entry. The `IsNotG2` hypothesis in
the construction and global Cayley converse includes irreducibility.

## Verification

The four revised source modules were accepted in the separate library at
`C:/Users/kayue/Desktop/ABPTV/tmp/highest-weight-lean-lib`. The combined
report `tmp/HighestWeightAllShortConverseAxioms.lean` was accepted. All
nine declarations depend only on `propext`, `Classical.choice`, and
`Quot.sound`, without `sorryAx` or an additional custom axiom.
Its output is
`tmp/highest-weight-all-short-converse-final-axioms-20261106.log`.
All temporary paths in this record are relative to
`C:/Users/kayue/Desktop/ABPTV`.

The source-check reports are
`tmp/highest-weight-coroot-plane-source-20261106.log`,
`tmp/highest-weight-short-root-length-source-20261106.log`,
`tmp/highest-weight-prescribed-cayley-coordinates-source-20261106.log`,
`tmp/highest-weight-prescribed-compact-coroot-source-20261106.log`, and
`tmp/highest-weight-all-compact-short-converse-source-20261106.log`.

The knowledge check reports zero errors and 28 warnings, with no added or
removed warning messages. The reverse-reference check reports 1628 matching
references, 76 Markdown-only references, five Lean-only references, and no
cross-mismatch. The original full characterization and its written proof,
before the formal-status discussion, were compared with the saved copy and
are preserved verbatim. The original theorem remains staged.

The final separate preview is
`tmp/highest-weight-all-short-converse-preview-20261106-reviewed`. The compact
coroot entry, supporting spectral-comparison entry, and staged full theorem
render with 167, 1014, and 312 mathematical expressions, respectively, without
mathematical rendering errors or reported rendering issues. The report is
`tmp/highest-weight-all-short-converse-render-20261106.json`.

The dated progress entry, compact-types catalogue, and local offline progress
page were updated. No full project build, commit, or remote publication is
asserted by this record.

## Remaining assertions of the original characterization

The original theorem has not been established. The remaining applications
include existence of the appropriate maximal-length families in every
nonexceptional component, comparison with arbitrary prescribed fundamental
Cartans, and the forward comparison for arbitrary prescribed split short
roots by Weyl transport from supported half-sums. The exceptional
noncompact short-root comparisons in odd-rank type \(B\) and type \(G_2\)
remain outstanding.

The componentwise reductive reduction, the original central double cover,
and the actual compact highest-weight argument also remain. The faithful
matrix-representation hypothesis has not been removed for nonlinear covers.
The new converse at a supplied Cayley Cartan must not be substituted for
these remaining assertions.
