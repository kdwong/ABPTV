# ABPTV 6.3 original-cover application checkpoint

The full paper lemma remains partial. No status, webpage, commit, or publication
change is justified by these intermediate checks alone.

## Checked assembly

`OriginalLatticeCommutator.lean`:
- `commutatorElement_lattice_of_root_endpoints`: original endpoint projection
  compatibility and the derived root endpoint formula extend to all coroot lattice
  pairs. Additive generation and normalized-form symmetry are proved dependencies.
- `range_eq_map_center_of_root_endpoints`: combines the preceding result with
  actual group evaluation, associated lattice image, and naturality to identify the
  compact image with the projection of the covering centre.

Both declarations passed ordinary Lean with an emitted olean and an axiom audit
containing only propext, Classical.choice, Quot.sound. Audit source:
`lean/tmp/OriginalLatticeCommutatorAudit.lean`.

The endpoint compatibility, metaplectic parity, and rank-one formula are still
explicit inputs at this intermediate layer. Separate original geometric theorems
must supply them in the final application; they must not become extra assumptions
of the claimed paper theorem. Parallel work owns original endpoint generation/sign
surjectivity, geometric endpoint substitution, and original ambient Cartan transport.

`ActualAssociatedLatticeImage.lean` is now also checked, with a dedicated emitted
olean. Both `odd_reciprocals_of_retained` and
`mem_range_associatedLatticeMap_of_retained_iff` audit to the same standard three
axioms, without warnings. The retained-branch oddness is derived from the actual
simply-laced-or-G2 branch. Audit source is the identical module plus print commands
under `lean/tmp/lattice-image-audit/`.

`OriginalCompactImageFromEndpoints.lean` has now passed ordinary Lean and emitted
its normal olean. It combines original endpoint generation/projection, the normalized
root commutator, and actual source cocharacter naturality into the original ambient
compact centre-image statement. Its independent axiom audit is running. This is
still an intermediate endpoint-data theorem, not the complete original geometric
application.

The independent audit of `original_compact_image_of_root_endpoints` completed:
only propext, Classical.choice, Quot.sound. Latest design lint remains the same
16 unrelated findings, with none in this continuation's new files.

## Scope qualification from independent review

Even a completed image composition here is a theorem for an actual chosen
`SplitRealRootDatum` realization of the rational original datum and a chosen
associated realization. The present modules do not construct rational P and its
original realization d from the bare Definition 1.1 group hypotheses. Associated
realization d' existence is also not proved in AssociatedSplitLinearGroup. The
root-index/coroot/pairing comparison IS derived once d is supplied. These are
different claims; the paper lemma must not be marked unconditionally complete
solely from the realized-root-datum image theorem.

Independent scope audit additionally confirms: rational P reduced/irreducible
properties are explicit appropriate paper hypotheses, not extracted from d here;
finite/free coroot lattice requirements are standard bookkeeping already supported
by finite generation and torsion-free finite-module freeness. The source compact
part is the canonical square-one subgroup L/2L, not an unspecified intersection
with an arbitrary maximal compact. Endpoint data, unlike realization existence,
are supplied by the original geometric criterion and the new rational bundle.

`OriginalCartanImageFromEndpoints.lean` passed its ordinary isolated-cache check
with no diagnostics. `original_cartan_images_of_root_endpoints` proves both actual
compact and full Cartan image conclusions, composing the canonical nested-cover
transport. Its independent audit is running. The complete compact dependency chain
was rebuilt successfully in the repaired cache: SplitTorusCompactCoordinates,
OriginalCompactSignMap, AssociatedAmbientCompactImage,
OriginalCompactCartanIdentification, OriginalCompactImageFromEndpoints.
The positive worker likewise rebuilt AssociatedCartanDifferential and
AssociatedPositiveCartanImage there. This avoids relying on stale instance-name
outputs in the shared build tree.

## Reconnection reconciliation

After Daniel reconnected, inspection found no surviving Lean jobs. The ordinary
full endpoint-image `.olean` was preserved; the retained/dual and rational/geometric
wrapper oleans were absent. Only missing checks were restarted. Lake startup was
slow; process-state guards prevented terminating a launcher once its actual compiler
child had appeared. The independent full endpoint-image audit remains pending at
this checkpoint. No uncertain run is counted as verified.

A direct geometric full-image draft (`OriginalGeometricCartanImage`) and geometric
retained/dual wrappers are prepared. Their dependency on the geometric compact
application must pass before they can be checked. Auxiliary reciprocal-length
integers are chosen internally in the geometric branch wrappers, not assumed.

Reconnected independent audit of `original_cartan_images_of_root_endpoints`
completed successfully (exit 0): only propext, Classical.choice, Quot.sound.
The ordinary theorem check and its audit are now both confirmed. No claim yet
about the still-running geometric and retained/dual substitutions.

Retained and dual endpoint-image branch wrappers in
`AssociatedOriginalCartanImages.lean` now passed the repaired-cache ordinary
check and standard-three-axiom audits. They derive the lattice radical condition
and positive-factor image internally. A harmless overlapping-instance warning
remains in the dual theorem. Geometric branch drafts are not yet checked.

`OriginalRationalEndpointBundle.lean` now passed (exit 0) with only the standard
three axioms. It constructs the index equivalence, coroot compatibility and actual
endpoint projection, derives metaplectic parity, and proves the rational endpoint
commutator formula. None of these are new assumptions in this bundle. Its repaired
cache olean was emitted. The direct geometric compact application is the next check.

## Direct actual-coroot route checkpoint
The following eight declarations now pass kernel compilation and axiom audit,
with only `propext`, `Classical.choice`, and `Quot.sound`:
- rationalRootPairing_crystallographic
- rationalRootPairing_pairingIn
- rationalRootPairing_reduced
- exists_rational_corootSpan_equiv
- rationalRootPairing_isIrreducible
- map_sign_range_eq_center_of_naturality
- subgroup_eq_map_squareOne_of_membership
- exists_actual_rational_coroot_lift
Audit: `lean/tmp/ActualRationalRouteAudit.log` (exit 0).
These construct the rational restriction of the actual real root system and its
integral cocharacter lift. They do not assert saturation of the original target
cocharacter lattice. Actual endpoint generation will provide compact surjectivity.
The compact direct application and original geometric integration remain pending;
this is not yet a claim of the unrestricted paper Lemma 6.3.

### Positive factor and compact subgroup checkpoint
`ActualCocharacterDifferential`, `ActualPositiveCartanImage`, and
`ActualPositiveCartanFromCoroots` now have ten principal declarations checked and
audited with only the standard three axioms. The positive image follows from
actual coroot spanning and the even-pairing radical, rather than an assumed
surjective differential. `OriginalCompactCartanFromInvolution` is also checked
and audited, deriving the original compact subgroup identification without a
target datum. `ActualCompactImageFromEndpoints` has passed its focused kernel
check; its full-Cartan extension and combined audit remain in progress.
Design lint remains at 16 pre-existing unrelated findings.

### Direct original image application audit complete
`actual_compact_image_of_root_endpoints` and
`actual_cartan_images_of_root_endpoints` both pass kernel checks and the combined
`lean/tmp/ActualCartanImagesAudit.log` audit (exit 0), depending only on
`propext`, `Classical.choice`, and `Quot.sound`. These retain exact source-map
cocharacter compatibility and derive both centre-image equalities without an
original target root-datum realization. The original geometric wrapper and
associated-source branch specialization are still being integrated; their final
statement must quantify source lattice types after choosing the actual Cartan
and preserve prescribed-map compatibility.
