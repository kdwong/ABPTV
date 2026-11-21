# ABPTV 6.3: original root-datum comparison checkpoint

## Derived comparison

`OriginalRootDatumComparison.lean` exports `SplitRealRootDatum.exists_original_root_comparison`. For the realized original root datum and the original geometric/tangent data, it constructs a root-index equivalence r and proves:

1. The algebraic character attached to r(i) is the realized datum's i-th root character.
2. The realized datum's i-th coroot cocharacter is the original geometric coroot at r(i).
3. The datum's integral root-coroot pairing is the actual Lie root system's Cartan integer at r(i), r(j).

None of the index equivalence, coroot equality, or Cartan-integer equality is assumed. The input adjoint-weight membership/exhaustiveness, tangent comparisons, geometric maximality, Cartan involution and compact-real-form hypotheses are exactly the existing original geometric data. The coroot comparison invokes the proved original geometric algebraic-coroot uniqueness theorem.

`CoweightRootDatumPairing` identifies the realized original coweight datum's integers with those of the rational pairing P. `RootPairingLengthComparison` then transports canonical root lengths, normalized lengths, maximality and G2 type. `RootPairingMetaplecticParity` identifies the positive integral-form order with canonical real root length and derives the odd-reciprocal criterion from the original metaplectic-root criterion. It also proves existence of the reciprocal integers rather than assume them.

`RootCommutatorNormalizedForm` derives the normalized integral-form row formula, symmetry and generator commutator exponent, and proves generation of the coroot lattice. `AlgebraicRootPairingComparison` derives algebraic pairing exponents from the original tangent facts. These are prerequisites for instantiating the full original-cover commutator formula, not an assertion that Lemma 6.3 is already complete.

## Import repair and verification scope

The original/algebraic root modules exposed a collision in stale anonymous real/complex algebraic-closure instances. SplitRealGroup source already had an explicit name. AssociatedSplitLinearGroup now explicitly names its local instance `associatedSplitGroupIsAlgClosure`, changing no mathematical definition or statement. SplitRealGroup, AssociatedSplitLinearGroup and AlgebraicRootIndexComparison were rebuilt in an isolated compiled-project cache, and the combined comparison was checked against that cache. Shared dependency compiler outputs were not overwritten.

The combined comparison passed ordinary Lean and emitted its olean in the isolated cache. Its final axiom audit is tracked separately. Component audits use only propext, Classical.choice and Quot.sound. No admitted proof, custom axiom, blanket full-project build, catalogue/status promotion, commit or publication is part of this checkpoint.

## Remaining original-cover assembly

The derived index/coroot/Cartan matrix comparison must be combined with the original prescribed endpoint projection and adjoint action, the original metaplectic criterion, and bilinear extension from the coroot generators. The actual torus/Cartan base equivalence must retain the original covering total subgroup. Standard base-isomorphism transport is provided separately, without changing the total group. Then the already verified compact image, positive image and full centre-factor assembly apply. Keep the numbered Lemma 6.3 partial until this original-cover application has been checked.

Final audit completed: `SplitRealRootDatum.exists_original_root_comparison` depends only on propext, Classical.choice, and Quot.sound. The original rational/geometric root comparison is therefore derived and checked, not an added hypothesis. The standard geometric coroot-uniqueness wrapper also passed its audit with the same standard axioms.

The original endpoint projection and adjoint-weight bridges are now also checked and audited in `OriginalRootEndpointComparison.lean`. They derive the projection from the actual normalized rotation and original ambient cocharacter differential, not from an assumed projected-endpoint equation. `DoubleCoverBaseEquivalence` passed focused checking and standard-axiom audits, retaining the original total group and kernel involution under base coordinates.

All newly audited standalone comparison helpers have been copied into the isolated root-comparison compiled cache for the next assembly. The combined `OriginalRootDatumComparison.olean` and repaired `AlgebraicRootIndexComparison.olean` remain isolated; do not replace them with the stale shared associated dependency chain. A future full publication must rebuild the live source dependency closure and run the full project checks. Latest design lint: 16 findings elsewhere, none in the new comparison modules or the named-instance source edit.

Endpoint comparison final cleanup passed with no warnings and standard axioms only; its stable compiled artifact has been refreshed in the isolated cache. The comparison continuation is complete as a verified prerequisite checkpoint. The exact remaining work is original-cover lattice sign-map construction/surjectivity using prescribed endpoint generation, application of the now-derived normalized commutator formula, and the already-proved compact/positive full-image assembly. No paper-status promotion is justified before that application is checked.
