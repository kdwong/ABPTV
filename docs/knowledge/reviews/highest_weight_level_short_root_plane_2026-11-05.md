# Highest-weight level: the short-root plane, 5 November 2026

## Established assertions

The following declarations have been incorporated into the principal sources:

- `compact_short_root_of_eigenvector_in_orthogonal_plane` in `ShortRootRankTwo`.
- `exists_fixed_minus_two_eigenvector_of_compact_plane`,
  `exists_brackets_normalizedShortGenerators_both`,
  `exists_fixed_eigenvector_of_normalizedShortGenerators`, and
  `normalizedRootGenerator_centralizes_orthogonal_plane_complement`
  in `CompactShortRootPlane`.
- `exists_fixed_eigenvector_centralizing_commonRootKernel_of_cayley`
  in `CompactShortRootPlane` combines the eigenvector and centralizer
  assertions for the same simultaneous Cayley transform.
- `exists_cayley_realCartan_fixes_commonRootKernel` and
  `centralizes_commonRootKernel_of_cayley` in `SimultaneousCayleyCartan`.

The original statement of
`exists_cayley_realCartan_with_imaginary_root_coordinates` is retained. Its proof
now follows from the strengthened construction that also fixes the common root
kernel pointwise. The original and retained signatures were compared directly.

## Verification

Lean accepted the three affected modules and the dependent module
`ImaginaryCorootConjugacy`, using the separate library at
`C:/Users/kayue/Desktop/ABPTV/tmp/highest-weight-lean-lib`.
The combined axiom report in `tmp/HighestWeightShortPlaneAxioms.lean` reports
only `propext`, `Classical.choice`, and `Quot.sound` for all eight declarations.
The report is preserved in `tmp/highest-weight-short-plane-final-axioms-20261105.log`.
These paths are relative to `C:/Users/kayue/Desktop/ABPTV`.

The knowledge-reference check reports 1541 matching references, 78 references
present only in Markdown, five present only in Lean, and no cross-mismatch.
The knowledge check still reports the two previously recorded unresolved
Harish–Chandra references and 27 warnings. Neither error concerns the changed
mathematical entry. Their declaration names are
`isHarishChandraModule_algebraAction_of_subquotient` and
`isHarishChandraModule_jointActionModuleLieHom_of_simpleSubquotient`.

The local rendering of `unitary_shimura.highest_weight_spectral_comparison`
contains 790 rendered mathematical expressions and no rendering errors.
The expanded proofs of the new eigenvector and common-kernel assertions were
also inspected visually. The rendering report is
`tmp/highest-weight-render-20261105.json`.

This record concerns the stated assertions. It does not assert that a full
project build has passed.

## Remaining assertions of Lemma 4.18

The principal highest-weight characterization remains staged. The eigenvector
must be identified with the prescribed imaginary short coroot after
simultaneous Cayley conjugation. Both directions of the comparison must then
be established for the complete prescribed root set. The exceptional
short-root cases in odd-rank type B and type G2, the reduction from the
original reductive covering group, and the application to its actual compact
highest weights remain outstanding. The maximal-length comparison currently
established for semisimple Lie algebras must also be applied component by
component in the original reductive setting.

For the next coroot identification, write $`H_j=j^\vee`$. The required
rank-two identities are

$$
H_\alpha=H_u+H_v,\qquad H_\gamma=H_u-H_v.
$$

For the signs $`r,s`$ supplied by the normalized brackets, choose
$`\delta\in\lbrace\alpha,-\alpha,\gamma,-\gamma\rbrace`$ satisfying
$`H_\delta=rH_u-sH_v`$. The correspondence
`exists_cayleyCartan_rootEquiv_preserves_length` then carries this coroot
to $`i\otimes(rZ_u-sZ_v)`$. Before applying the compactness criterion,
imaginarity of the resulting short root and the involution signs on the
two long end root spaces must be proved for this construction.
