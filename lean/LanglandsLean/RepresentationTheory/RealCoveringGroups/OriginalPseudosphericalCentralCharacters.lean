import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactCartanCenter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSymplecticExclusion
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSpinExclusion
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSplitCartanClassification
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OddTypeCPseudosphericalCenter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.F4PseudosphericalCenter
import LanglandsLean.AlgebraicGroups.RootData.ClassifiedRootLengths

/-!
# The original nonexceptional global-central-character bijection

This is the corrected form of ABPTV Lemma 5.1(1). The exclusions are
the even-rank split symplectic groups and all split spin groups of type
`B` of rank at least two. The original group, geometric
Borel, compact-real-form involution and connected nontrivial double cover
are retained. Genuine pseudospherical representations are the existing
spectral object property on FDRep; their classes are the existing quotient
by categorical isomorphism, never defined as central characters.

The Spin group uses the signed weighted sum of squares and the canonical
Clifford module topology. The remaining comparison derives the corrected
Dynkin-type exclusions from the exclusions of the named real groups.

Home node: `unitary_shimura.original_pseudospherical_central_character_bijection`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

open scoped RealGroupPoints
attribute [local instance] originalCompactComponentsAlgClosure

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "Model" Y:arg => (Fin (realPointsDimension (Over.left (Grp.X Y))) → ℝ)
local notation "Chart" Y:arg => 𝓘(ℝ, Model Y)

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected (G.X.left ↘ Spec R)]

local notation "Tangent" => GroupLieAlgebra (Chart G) (S ⟶ G.X)

attribute [local instance] finiteDimensionalGroupLieAlgebra

variable (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
  (θ : MulAut (S ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
  (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
    {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [T2Space E] [ConnectedSpace E]
  (C : RealCoveringGroup.AlgebraicDoubleCover (S ⟶ G.X) E)
  (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)))

attribute [local instance] spinCliffordTopology

include ϑ hϑ hθ hc hp in
open scoped Classical in
set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 7200000 in
/-- The Cartan-type hypotheses are used on the splitting Cartans negated by the involution.

Blueprint: unitary_shimura.original_pseudospherical_central_character_bijection_by_type
-/
theorem exists_original_pseudospherical_global_central_character_bijection_of_classified_type_on_antiFixed
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (B₀ : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B₀)
    (t : TauCeti.DynkinType) (hValid : t.Valid)
    (hType : ∀ (a : LieSubalgebra ℝ Tangent) [a.IsCartanSubalgebra]
      [IsTriangularizable ℝ a Tangent] [LieAlgebra.IsSimple ℝ Tangent]
      (hs : ContMDiff (Chart G) (Chart G) ∞ θ)
      (hsi : ContMDiff (Chart G) (Chart G) ∞ θ.symm)
      (_ : ∀ x : a, mulAutDifferential θ hs hsi (x : Tangent) = -(x : Tangent)),
      ∃ b : (IsKilling.rootSystem a).Base,
        TauCeti.HasCartanType (IsKilling.rootSystem a) b t)
    (hNotB : ∀ r, t ≠ .B r) (hNotEvenC : ∀ r, Even r → t ≠ .C r) :
    let B := subgroupSchemePoints G B₀ S
    let A := borelThetaIntersection θ B
    let Kt := C.preimage (cartanFixedSubgroup θ)
    let D := C.preimage (compactCartanIntersection θ B)
    ∃ (nA nK : ℕ) (cA : ChartedSpace (Fin nA → ℝ) A) (cK : ChartedSpace (Fin nK → ℝ) Kt),
      let := cA
      let := cK
      let IA := 𝓘(ℝ, Fin nA → ℝ)
      let IK := 𝓘(ℝ, Fin nK → ℝ)
      ∃ (hLA : LieGroup IA ∞ A) (hLK : LieGroup IK ∞ Kt) (hcomp : CompactSpace Kt),
        let := hLA
        let := hLK
        let := hcomp
        ∃ (a : LieSubalgebra ℝ Tangent) (ha : a.IsCartanSubalgebra)
          (hs : ContMDiff (Chart G) (Chart G) ∞ θ)
          (hsi : ContMDiff (Chart G) (Chart G) ∞ θ.symm),
          let := ha
          ∃ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Tangent)
            (rot : a.root → ℝ → Kt)
            (hR : IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA)
              C B (cartanFixedSubgroup θ) (compactCartanIntersection θ B) θ hs hsi a φ rot),
            let P : ObjectProperty (FDRep ℂ D) :=
              fun δ ↦ (preimageCover C (compactCartanIntersection θ B)).IsGenuine δ.ρ ∧
                IsPseudosphericalMType hR δ.ρ
            let X := Quotient (isIsomorphicSetoid P.FullSubcategory)
            ∃ (j : Subgroup.center E →* Subgroup.center D)
              (e : X ≃ {χ : Subgroup.center E →* ℂˣ |
                χ ⟨C.z, z_mem_center C⟩ = -1}),
              (∀ z, (((j z : D) : E)) = (z : E)) ∧
              ∀ (δ : P.FullSubcategory) (z : Subgroup.center E) (v : δ.obj),
                δ.obj.ρ (j z : D) v =
                  (((e (Quotient.mk _ δ)).1 z : ℂ) • v) := by
  classical
  let B := subgroupSchemePoints G B₀ S
  let M := compactCartanIntersection θ B
  let D := C.preimage M
  let : ChartedSpace (Model G) E := localHomeomorphPullbackChartedSpace hp.isLocalHomeomorph
  let : LieGroup (Chart G) ∞ E := localHomeomorphPullback_lieGroup C.proj hp.isLocalHomeomorph
  have hC : IsLieGroupDoubleCover (IG := Chart G) (IE := Chart G) C :=
    ⟨hp, (localHomeomorphPullback_isLocalDiffeomorph hp.isLocalHomeomorph).contMDiff⟩
  have hGobj : Grp.mk (G.X.left.asOver (Spec R)) = G := rfl
  have hsimple' := hG.isGeometricallyAlmostSimple
  have hsplit' := hG.hasSplitMaximalTorus
  have hsimple : IsGeometricallyAlmostSimple ℝ ℂ G := hGobj ▸ hsimple'
  have hsplit : HasSplitMaximalTorus ℝ ℂ G := hGobj ▸ hsplit'
  let : GeometricallyConnected G.X.hom := ‹GeometricallyConnected (G.X.left ↘ Spec R)›
  obtain ⟨T, hT, hSplit, hTB, hstable⟩ :=
    exists_original_compatible_splitMaximalTorus G hsimple hsplit B₀ hB ϑ hϑ θ hθ hc
  have hA := borelThetaIntersection_geometricBorel_eq_stable_splitTorus
    G T B₀ hT hSplit hB hTB ϑ hϑ θ hθ hc hstable
  let TT := (T : Grp (Over (Spec R)))
  let : IsClosedImmersion T.arrow.hom.hom.left := hT.1
  let : IsAffine TT.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
  let : Smooth TT.X.hom := hSplit.smooth
  let : T.arrow.hom.hom.left.IsOver (Spec R) := ⟨Over.w T.arrow.hom.hom⟩
  let : CompactSpace (cartanFixedSubgroup θ) :=
    cartanFixedSubgroup_compactSpace_of_compact_realForm G.X.left ϑ.hom.hom θ hθ hc
  let : Finite M := (compactCartanIntersection_finite_and_sq_eq_one G T hT.1 hSplit θ B hA).1
  let : Finite D := finite_preimage_of_finite C M
  let J : (S ⟶ TT.X) →* (S ⟶ G.X) := ((yonedaGrp.map T.arrow).app (op S)).hom
  have hcomm (x y : borelThetaIntersection θ B) : Commute (x : S ⟶ G.X) (y : S ⟶ G.X) := by
    have hrange : borelThetaIntersection θ B = J.range := hA
    obtain ⟨u, hu⟩ := (show (x : S ⟶ G.X) ∈ J.range from hrange ▸ x.property)
    obtain ⟨v, hv⟩ := (show (y : S ⟶ G.X) ∈ J.range from hrange ▸ y.property)
    rw [← hu, ← hv]
    exact (show Commute u v from realPoints_mul_comm TT hSplit u v).map J
  obtain ⟨nA, nK, cA, cK, hLA, hLK, hcomp, a, ha, hs, hsi, hrad, φ, rot, χ, c, f, F, hR,
    hχ, hχall, hcoroot, hd, hf, hdf, hF, hproj, hi, hneg, hlength, hG2, eA, heA, hχd, hcd, hgen⟩ :=
      exists_original_metaplectic_root_criterion G T hT hSplit ϑ hϑ θ hθ B hA hc C hC hsimple
  let := cA
  let := cK
  let := hLA
  let := hLK
  let := hcomp
  let := ha
  let := hrad
  let := hR.2.2.2.2.1
  let := isSimple_realLie_of_geometricallyAlmostSimple G hsimple
  let Q := IsKilling.rootSystem a
  let Bform := Q.posRootForm ℤ
  obtain ⟨b, hb⟩ := hType a hs hsi hneg
  have hBase := center_le_original_compactCartanIntersection G ϑ hϑ θ hθ hc hG B₀ hB
  have hED : Subgroup.center E ≤ D := by
    rw [center_eq_preimage_center_of_preconnected C]
    exact fun _ hx ↦ hBase hx
  let j : Subgroup.center E →* Subgroup.center D :=
    (Subgroup.inclusion hED).codRestrict (Subgroup.center D) (fun z ↦ by
      rw [Subgroup.mem_center_iff]
      intro x
      exact Subtype.ext ((Subgroup.mem_center_iff.mp z.property) (x : E)))
  have hcard : 0 < b.support.card := by
    rw [hb.card_support]
    exact TauCeti.DynkinType.rank_pos hValid
  obtain ⟨α₀, _⟩ := Finset.card_pos.mp hcard
  let : Nonempty a.root := ⟨α₀⟩
  by_cases hall : ∀ α, IsMetaplecticRankOneMap
      (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := Chart G) sl2DoubleCover (F α)
  · obtain ⟨e, he⟩ := exists_pseudosphericalGlobalCentralCharacterEquiv_of_all_metaplectic
      hR hp hi f hf hdf F hproj hF hneg hcomm hED hall
    exact ⟨nA, nK, cA, cK, hLA, hLK, hcomp, a, ha, hs, hsi, φ, rot, hR, j, e, fun _ ↦ rfl, he⟩
  have hne : ¬Q.IsG2 := fun h ↦ hall (hG2 h)
  have hnot := (RootPairing.not_isG2_iff_isNotG2 Q).mp hne
  have hsl : ¬t.IsSimplyLaced := by
    intro h
    have hmax := Langlands.RootData.maximal_rootLength_of_hasCartanType_isSimplyLaced
      Q b hb h Bform
    exact hall fun α ↦ (hlength hnot α).mpr (hmax α)
  have hcases : t = .F4 ∨ ∃ n : ℕ, Even n ∧ t = .C (n + 1) := by
    cases t with
    | B r => exact (hNotB r rfl).elim
    | C r =>
        have hr := TauCeti.DynkinType.valid_C.mp hValid
        obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp (fun h ↦ hNotEvenC r h rfl)
        exact Or.inr ⟨r - 1, ⟨k, by omega⟩, congrArg TauCeti.DynkinType.C (by omega)⟩
    | F4 => exact Or.inl rfl
    | G2 => exact (hne ((Langlands.RootData.hasCartanType_G2_iff Q b).mp hb)).elim
    | A r => exact (hsl (TauCeti.DynkinType.isSimplyLaced_A r)).elim
    | D r => exact (hsl (TauCeti.DynkinType.isSimplyLaced_D r)).elim
    | E6 => exact (hsl TauCeti.DynkinType.isSimplyLaced_E6).elim
    | E7 => exact (hsl TauCeti.DynkinType.isSimplyLaced_E7).elim
    | E8 => exact (hsl TauCeti.DynkinType.isSimplyLaced_E8).elim
  have hsquare (α : a.root) : (prescribedRootElements hR α : E) ^ 2 = 1 ↔
      ¬ ∀ β, Bform.rootLength β ≤ Bform.rootLength α := by
    constructor
    · intro h hmax
      have he := (prescribedRootElements_sq_eq_kernel_iff_isMetaplectic
        hR hp hi f hf hdf F hproj hF α).mpr ((hlength hnot α).mpr hmax)
      exact C.z_ne_one ((congrArg (fun x : D ↦ (x : E)) he).symm.trans h)
    · intro h
      exact congrArg (fun x : D ↦ (x : E))
        (prescribedRootElements_sq_eq_one_and_mem_center_of_not_metaplectic
          hR hp hi f hf hdf F hproj hF hneg hcomm α (fun hm ↦ h ((hlength hnot α).mp hm))).1
  obtain ⟨d, i, hclosed⟩ := exists_closedImmersion_generalLinear (k := ℝ) G.X.left
  let : IsClosedImmersion i.hom.hom.left := hclosed
  let A₀ := Matrix (Fin d) (Fin d) ℝ
  let : CompleteSpace A₀ := FiniteDimensional.complete ℝ A₀
  let ρ : (S ⟶ G.X) →* A₀ˣ := generalLinearRealPointHom G.X.left d i
  have hρ : ContMDiff (Chart G) 𝓘(ℝ, A₀) ∞ ρ := TauCeti.Lie.contMDiff_of_continuous_monoidHom ρ
    (continuous_generalLinearRealPointHom G.X.left d i)
  have hρi := injective_generalLinearRealPointHom G.X.left d i
  rcases hcases with rfl | ⟨n, hn, rfl⟩
  · obtain ⟨e, e₀, hes, hpair, href⟩ :=
      Langlands.RootData.exists_f4_indexing_of_hasCartanType Q b hb
    let ℓ (i : Fin 48) := Bform.rootLength (e.symm i)
    have hlen (i j : Fin 48) :
        (TauCeti.DynkinType.f4Root j ⬝ᵥ TauCeti.DynkinType.f4Coroot i) * ℓ i =
          (TauCeti.DynkinType.f4Root i ⬝ᵥ TauCeti.DynkinType.f4Coroot j) * ℓ j := by
      have h := Bform.pairingIn_mul_eq_pairingIn_mul_swap (e.symm i) (e.symm j)
      simp only [hpair] at h
      simpa only [ℓ, e.apply_symm_apply] using h
    have hsq (α : a.root) :
        (prescribedRootElements hR α : E) ^ 2 = 1 ↔ Langlands.RootData.f4ShortRoot (e α) := by
      have hmax : (∀ β, Bform.rootLength β ≤ Bform.rootLength α) ↔
          ∀ j, ℓ j ≤ ℓ (e α) := by
        constructor
        · intro h j
          simpa only [ℓ, e.symm_apply_apply] using h (e.symm j)
        · intro h β
          simpa only [ℓ, e.symm_apply_apply] using h (e β)
      have hshort := Langlands.RootData.f4_shortRoot_iff_not_maximal_length ℓ
        (fun i ↦ Bform.rootLength_pos (e.symm i)) hlen (e α)
      exact (hsquare α).trans ((not_congr hmax).trans hshort.symm)
    obtain ⟨u₀, hu₀⟩ := exists_projected_signBasis_of_splitCartan
      G T hT.1 hSplit ϑ hϑ hθ hA eA b hR hp hi hneg f hf hdf hgen
    let reindex : Multiplicative (Fin 4 → ZMod 2) ≃* Multiplicative (b.support → ZMod 2) :=
      { toFun := fun x ↦ Multiplicative.ofAdd (x.toAdd ∘ e₀)
        invFun := fun x ↦ Multiplicative.ofAdd (x.toAdd ∘ e₀.symm)
        left_inv := fun x ↦ congrArg Multiplicative.ofAdd
          (funext fun i ↦ congrArg x.toAdd (e₀.apply_symm_apply i))
        right_inv := fun x ↦ congrArg Multiplicative.ofAdd
          (funext fun i ↦ congrArg x.toAdd (e₀.symm_apply_apply i))
        map_mul' := fun _ _ ↦ rfl }
    let u := reindex.trans u₀
    let s (i : Fin 4) : a.root := (e₀.symm i).val
    have hsIndex (i : Fin 4) : e (s i) = Fin.castAdd 44 i := by
      simpa only [s, e₀.apply_symm_apply] using hes (e₀.symm i)
    have hu (i : Fin 4) : u (Multiplicative.ofAdd (Pi.single i 1)) =
        (preimageCover C M).proj (prescribedRootElements hR (s i)) := by
      have hr : reindex (Multiplicative.ofAdd (Pi.single i 1)) =
          Multiplicative.ofAdd (Pi.single (e₀.symm i) 1) := by
        apply congrArg Multiplicative.ofAdd
        funext j
        let v : Fin 4 → ZMod 2 := Pi.single i 1
        let w : b.support → ZMod 2 := Pi.single (e₀.symm i) 1
        change v (e₀ j) = w j
        by_cases h : j = e₀.symm i
        · subst j
          simp [v, w]
        · have h' : e₀ j ≠ i := fun he ↦ h (e₀.injective (he.trans (e₀.apply_symm_apply i).symm))
          simp [v, w, Pi.single_apply, h, h', Ne.symm h, Ne.symm h']
      change u₀ (reindex (Multiplicative.ofAdd (Pi.single i 1))) = _
      rw [hr, hu₀]
    have hparity (α β : a.root) :
        LieGroups.lieAdjoint (I := Chart G) (C.proj (prescribedRootElements hR β : E))
          (normalizedRootGenerator (φ α)) =
            if Even (TauCeti.DynkinType.f4Root (e α) ⬝ᵥ TauCeti.DynkinType.f4Coroot (e β))
            then normalizedRootGenerator (φ α) else -normalizedRootGenerator (φ α) := by
      have h := lieAdjoint_prescribedRootElement_eq_ite_pairingIn G TT T.arrow hSplit
        eA heA hR hneg α β (χ α) (c β) (hχ α).2 (hχd α) (hcd β) (f β) (hf β) (hdf β)
      rwa [hpair] at h
    have hcompl := isCompl_globalCenter_f4_shortEndpoints
      hR f hf hdf hp hneg ρ hρ hρi hi hcomm hED e s hsIndex u hu href hparity hsq
    obtain ⟨eχ, heχ⟩ := exists_pseudosphericalGlobalCentralCharacterEquiv_of_involutive_endpoints
      hR hp hi f hf hdf F hproj hF hneg hcomm hED hcompl
    exact ⟨nA, nK, cA, cK, hLA, hLK, hcomp, a, ha, hs, hsi, φ, rot, hR, j, eχ, fun _ ↦ rfl, heχ⟩
  · obtain ⟨e, hpair, href⟩ := Langlands.RootData.exists_typeC_indexing_of_hasCartanType Q b hb
    let ℓ (i : TauCeti.DynkinType.TypeCIndex (n + 1)) := Bform.rootLength (e.symm i)
    have hlen (i j : TauCeti.DynkinType.TypeCIndex (n + 1)) :
        Langlands.RootData.typeCPair j i * ℓ i = Langlands.RootData.typeCPair i j * ℓ j := by
      have h := Bform.pairingIn_mul_eq_pairingIn_mul_swap (e.symm i) (e.symm j)
      simp only [hpair] at h
      simpa only [ℓ, e.apply_symm_apply] using h
    have hsq (α : a.root) :
        (prescribedRootElements hR α : E) ^ 2 = 1 ↔ (e α).1 ≠ (e α).2.1 := by
      have hmax : (∀ β, Bform.rootLength β ≤ Bform.rootLength α) ↔
          ∀ j, ℓ j ≤ ℓ (e α) := by
        constructor
        · intro h j
          simpa only [ℓ, e.symm_apply_apply] using h (e.symm j)
        · intro h β
          simpa only [ℓ, e.symm_apply_apply] using h (e β)
      have hshort := Langlands.RootData.typeC_shortRoot_iff_not_maximal_length ℓ
        (fun i ↦ Bform.rootLength_pos (e.symm i)) hlen (e α).1 (e α).2.1 (e α).2.2
      exact (hsquare α).trans ((not_congr hmax).trans hshort.symm)
    have hparity (α β : a.root) :
        LieGroups.lieAdjoint (I := Chart G) (C.proj (prescribedRootElements hR β : E))
          (normalizedRootGenerator (φ α)) =
            if Even (Langlands.RootData.typeCPair (e α) (e β))
            then normalizedRootGenerator (φ α) else -normalizedRootGenerator (φ α) := by
      have h := lieAdjoint_prescribedRootElement_eq_ite_pairingIn G TT T.arrow hSplit
        eA heA hR hneg α β (χ α) (c β) (hχ α).2 (hχd α) (hcd β) (f β) (hf β) (hdf β)
      rwa [hpair] at h
    have hcompl := isCompl_globalCenter_odd_typeC_shortEndpoints
      hR f hf hdf hp hneg ρ hρ hρi hi hcomm hED hgen hn e href hparity hsq
    obtain ⟨eχ, heχ⟩ := exists_pseudosphericalGlobalCentralCharacterEquiv_of_involutive_endpoints
      hR hp hi f hf hdf F hproj hF hneg hcomm hED hcompl
    exact ⟨nA, nK, cA, cK, hLA, hLK, hcomp, a, ha, hs, hsi, φ, rot, hR, j, eχ, fun _ ↦ rfl, heχ⟩

include ϑ hϑ hθ hc hp in
set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5000000 in
/-- Under the corrected exclusions in Lemma 5.1(1), restriction to the actual global
covering center is a bijection on genuine pseudospherical Cartan classes.
Its evaluation is the literal scalar action on every representative.
This is the central-character comparison for Proposition 5.6(4).

Blueprint: unitary_shimura.original_pseudospherical_central_character_bijection
-/
theorem exists_original_pseudospherical_global_central_character_bijection
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (B₀ : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B₀)
    (hSp : ∀ n : ℕ, 1 ≤ n →
      ¬ Nonempty ((S ⟶ G.X) ≃ₜ* Matrix.symplecticGroup (Fin (2 * n)) ℝ))
    (hSpin : ∀ r : ℕ, 2 ≤ r → ¬ Nonempty ((S ⟶ G.X) ≃ₜ* spinGroup
      (QuadraticMap.weightedSumSquares ℝ
        (Sum.elim (fun _ : Fin (r + 1) ↦ (1 : ℝ))
          (fun _ : Fin r ↦ (-1 : ℝ)))))) :
    let B := subgroupSchemePoints G B₀ S
    let A := borelThetaIntersection θ B
    let Kt := C.preimage (cartanFixedSubgroup θ)
    let D := C.preimage (compactCartanIntersection θ B)
    ∃ (nA nK : ℕ) (cA : ChartedSpace (Fin nA → ℝ) A) (cK : ChartedSpace (Fin nK → ℝ) Kt),
      let := cA
      let := cK
      let IA := 𝓘(ℝ, Fin nA → ℝ)
      let IK := 𝓘(ℝ, Fin nK → ℝ)
      ∃ (hLA : LieGroup IA ∞ A) (hLK : LieGroup IK ∞ Kt) (hcomp : CompactSpace Kt),
        let := hLA
        let := hLK
        let := hcomp
        ∃ (a : LieSubalgebra ℝ Tangent) (ha : a.IsCartanSubalgebra)
          (hs : ContMDiff (Chart G) (Chart G) ∞ θ)
          (hsi : ContMDiff (Chart G) (Chart G) ∞ θ.symm),
          let := ha
          ∃ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Tangent)
            (rot : a.root → ℝ → Kt)
            (hR : IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA)
              C B (cartanFixedSubgroup θ) (compactCartanIntersection θ B) θ hs hsi a φ rot),
            let P : ObjectProperty (FDRep ℂ D) :=
              fun δ ↦ (preimageCover C (compactCartanIntersection θ B)).IsGenuine δ.ρ ∧
                IsPseudosphericalMType hR δ.ρ
            let X := Quotient (isIsomorphicSetoid P.FullSubcategory)
            ∃ (j : Subgroup.center E →* Subgroup.center D)
              (e : X ≃ {χ : Subgroup.center E →* ℂˣ |
                χ ⟨C.z, z_mem_center C⟩ = -1}),
              (∀ z, (((j z : D) : E)) = (z : E)) ∧
              ∀ (δ : P.FullSubcategory) (z : Subgroup.center E) (v : δ.obj),
                δ.obj.ρ (j z : D) v =
                  (((e (Quotient.mk _ δ)).1 z : ℂ) • v) := by
  obtain ⟨t, hValid, hType⟩ :=
    exists_original_common_antiFixed_cartan_type G ϑ hϑ θ hθ hc C hp hG B₀ hB
  have hNotB (r : ℕ) : t ≠ .B r := by
    intro he
    subst t
    have hr : 2 ≤ r := TauCeti.DynkinType.valid_B.mp hValid
    exact hSpin r hr (nonempty_original_spinMulHomeomorph_of_antiFixed_cartan_type
      G ϑ hϑ θ hθ hc C hp hG B₀ hB hr hType)
  have hNotEvenC (r : ℕ) (hr : Even r) : t ≠ .C r := by
    intro he
    subst t
    have hrank : 3 ≤ r := TauCeti.DynkinType.valid_C.mp hValid
    have hGroup := nonempty_original_symplecticMulHomeomorph_of_antiFixed_cartan_type
      G ϑ hϑ θ hθ hc C hp hG B₀ hB (r := r) (by omega) hType
    obtain ⟨n, hn⟩ := hr
    have hnpos : 1 ≤ n := by omega
    have he : r = 2 * n := by omega
    rw [he] at hGroup
    exact hSp n hnpos hGroup
  exact exists_original_pseudospherical_global_central_character_bijection_of_classified_type_on_antiFixed
    G ϑ hϑ θ hθ hc C hp hG B₀ hB t hValid hType hNotB hNotEvenC

end Langlands.RealCoveringGroups
