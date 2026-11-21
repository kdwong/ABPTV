ABPTV Lemma 6.3: literal source application review

Scope: this is an application chain for the checked identification/transport APIs,
not a claim that the final geometric branch drafts have passed verification.

1. Source coordinates and square-one subgroup
Given the supplied associated split root-datum realization d' on G'/P', put
  T' := Subobject.underlying.obj P'
  j' := ((yonedaGrp.map P'.arrow).app (op (specOver ℝ ℝ))).hom
  N := d'.cocharacterSignHom.range.
With the source lattice finite/free instances, take
  hN p := d'.mem_range_cocharacterSignHom_iff p.
This proves p ∈ N iff p^2=1 for the actual real torus, not an assumed quotient.

2. Identify the literal compact subgroup
Supply the source paper setup: algebraic involution ϑ', its real automorphism θ',
ϑ'≫ϑ'=1, real-map compatibility, B', and
  hA' : borelThetaIntersection θ' B' = subgroupSchemePoints G' P' pt,
plus CompactSpace (cartanFixedSubgroup θ'). The latter may be derived from the
source compact-real-form hypothesis. d'.maximal.1 gives the closed subgroup
hypothesis; d'.split gives splitness. Derive affine instances from d'.algebraic.
Apply
  originalCompactCartan_eq_map_squareOne_of_involution
    G' P' d'.maximal.1 d'.split ϑ' hϑ' θ' hreal' B' hA' N hN.
Conclusion:
  Mℓ := compactCartanIntersection θ' B' = N.map j'.
These source involution/maximal-compact choices are paper setup data. A generic
d' alone does not select Kℓ, Bℓ, or their compatibility.

3. Transport to the actual embedded source Cartan
Let Aℓ := j'.range (definitionally subgroupSchemePoints G' P' pt), and let
  F := originalTargetInclusion.comp (realPointsMap f').
Take hj' := subgroupSchemePoints_injective G' P' pt and define
  Ψ := actualCartanSourceMap j' hj' F : Aℓ →* originalAmbientGroup.
Then the checked theorems give
  actualCartanSourceMap_range j' hj' F : Ψ.range = F.range,
  actualCartanSourceMap_compact_image j' hj' F N :
    ((N.map j').subgroupOf Aℓ).map Ψ = N.map F.
Rewrite N.map j' with the equality in step 2 and N.map F / F.range with the
final branch compact/full image equalities. This yields the images of literal
Mℓ inside actual Aℓ, and actual Aℓ itself, as the projected centres of the
original covering compact Cartan and original covering full Cartan respectively.
No substitute original group or target datum is introduced.

4. Identify the prescribed Definition 6.1 map
Use d'.torusHom_eq_of_prescribed_actualCocharacters with actual target splitness
and k=κ.comp ψ. Any named algebraic map with the prescribed cocharacter action
  d'.cocharacter y ≫ f = (κ (ψ y)).toMul
is equal to the constructed f'. Thus the image conclusions apply to the named
Definition 6.1 Ψ, not just an unspecified map with the same image.
The retained ψ is multiplication by 2; the dual ψ is twice the normalized Γ.

Verification evidence: ActualTorusMapUniqueness, ActualCartanSourceTransport,
OriginalCompactCartanFromInvolution, and SplitTorusCompactCoordinates were checked
in the isolated repaired cache; audits contain only propext, Classical.choice,
Quot.sound. This review required no new compiler runs.

