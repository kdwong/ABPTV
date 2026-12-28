# Highest-weight level: the compact short coroot, 6 November 2026

## Established assertions

The new entry `unitary_shimura.compact_short_coroot_of_cayley` proves the
comparison at a simultaneous Cayley Cartan under its stated root-family
hypotheses. For orthogonal short roots with long ends in the selected family,
the compact imaginary coroot is precisely

$$
\frac{i}{2}[Z_\gamma,Z_\alpha].
$$

Its root has the original short root's canonical squared length. A compact
identity-component rotation conjugates the prescribed $`iZ_\alpha`$ to this
coroot in a faithful smooth real matrix realization.

The declarations are:

- `exists_root_coroot_eq_signed_long_sum` in `ShortRootRankTwo`;
- `opposite_root_is_noncompact_of_imaginary_noncompact` in `CayleyCartanRoot`;
- `noncompact_imaginary_root_of_normalized_cayley` and
  `exists_compact_imaginary_short_coroot_of_normalized_cayley`
  in `CompactShortCoroot`;
- `exists_compactIdentity_conjugates_short_generator_of_cayley`
  in `ImaginaryCorootConjugacy`.

The first two declarations belong to the preceding spectral-comparison entry.
The last three belong to the new compact-coroot entry. Existing theorem
statements were retained.

## Verification

Lean accepted the four affected modules in the separate library at
`C:/Users/kayue/Desktop/ABPTV/tmp/highest-weight-lean-lib`.
The combined report `tmp/HighestWeightCompactCorootAxioms.lean` gives only
`propext`, `Classical.choice`, and `Quot.sound` for all five new declarations.
Its output is preserved in `tmp/highest-weight-compact-coroot-axioms-20261106.log`.
These temporary paths are relative to `C:/Users/kayue/Desktop/ABPTV`.

The reverse-reference check reports 1557 matching references, 78 present only
in Markdown, five present only in Lean, and no cross-mismatch. Other work was
also changing the repository, so these totals concern the recorded check.

The knowledge check reports the two previously recorded unresolved
Harish–Chandra declaration references and 28 warnings. The additional warning
relative to the preceding record concerns the source-local reference
“Lemma 4.20” in `linear_pseudospherical_types`; it does not concern the changed
compact-coroot entry. The unresolved declaration names remain
`isHarishChandraModule_algebraAction_of_subquotient` and
`isHarishChandraModule_jointActionModuleLieHom_of_simpleSubquotient`.

This record does not assert that a full project build has passed.

## Scope and remaining assertions

The `IsNotG2` hypothesis used by the root-string results includes
irreducibility. The new proposition and corollary state this hypothesis
explicitly. They prove the forward comparison at the associated Cayley
Cartan for a supplied family of maximal-length roots containing the two
long ends. They do not establish the required family for every root-system
type or the converse for every prescribed compact short coroot.

The original highest-weight characterization remains staged. Its requirements
at arbitrary prescribed fundamental Cartans, its exceptional short-root cases
in odd-rank type B and type G2, and its application to the original reductive
covering group and actual highest weights remain outstanding. The componentwise
extension must preserve the original distinction between long and strictly
shorter roots.

For a broader rank-two comparison, the four-coroot-eigenvalue exclusion can
be proved using
`RootPairing.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed`, which requires
neither irreducibility nor exclusion of type G2. The present `IsNotG2` result
should not be read as such an extension. Existing statements must remain
available when deriving the broader assertion.
