import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalMetaplecticRootCriterion
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRootEndpointComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactCartanFromInvolution
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringCartanCenterFactors
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RationalRootPairingSpan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootPairingMetaplecticParity

/-! # The real Hilbert symbol on the original split Cartan

The real Hilbert symbol is minus one on a pair of negative real units and one
otherwise. In a double cover its value minus one is represented by the
nonidentity element of the covering kernel.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold commutatorElement

namespace Langlands.RealCoveringGroups

private theorem commutatorElement_eq_of_square_factors
    {T G E : Type*} [CommGroup T] [Group G] [Group E]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (j : T →* G) (χ : T →* ℝˣ) (c : ℝˣ →* T) (t : ℤ)
    (a m w : T) (ha : m * w ^ 2 = a)
    (x : ℝˣ) (u v u₀ v₀ : E)
    (hu : C.proj u = j a) (hv : C.proj v = j (c x))
    (hu₀ : C.proj u₀ = j m) (hv₀ : C.proj v₀ = j (c (-1)))
    (hcomm : ⁅u₀, v₀⁆ = if (χ m : ℝ) < 0 then C.z ^ t else 1) :
    ⁅u, v⁆ = if (χ a : ℝ) < 0 ∧ (x : ℝ) < 0 then C.z ^ t else 1 := by
  let J := j.rangeRestrict
  let : CommGroup j.range := { (inferInstance : Group j.range) with
    mul_comm := fun a b ↦ by
      obtain ⟨p, rfl⟩ := j.rangeRestrict_surjective a
      obtain ⟨q, rfl⟩ := j.rangeRestrict_surjective b
      rw [← map_mul, ← map_mul, mul_comm] }
  let D := preimageCover C j.range
  let c' := J.comp c
  have hpair (b d : T) (r s : E) (hr : C.proj r = j b) (hs : C.proj s = j d) :
      ((commutatorPairing D (J b) (J d) : C.preimage j.range) : E) = ⁅r, s⁆ := by
    let r' : C.preimage j.range := ⟨r, b, hr.symm⟩
    let s' : C.preimage j.range := ⟨s, d, hs.symm⟩
    rw [← show D.proj r' = J b from Subtype.ext hr,
      ← show D.proj s' = J d from Subtype.ext hs, commutatorPairing_apply_proj]
    rfl
  have hsquare : J w ^ 2 ∈ commutatorRadical D := by
    rw [← map_center_eq_commutatorRadical]
    exact square_mem_doubleCover_center_image D (J w)
  have hsign : (χ a : ℝ) < 0 ↔ (χ m : ℝ) < 0 := by
    rw [← ha, map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val]
    have hw := sq_pos_of_ne_zero (Units.ne_zero (χ w))
    constructor
    · intro h
      by_contra! hm
      exact (not_lt_of_ge (mul_nonneg hm hw.le)) h
    · intro h
      exact mul_neg_of_neg_of_pos h hw
  rw [← hpair a (c x) u v hu hv]
  simp only [hsign]
  change ((commutatorPairing D (J a) (c' x) : C.preimage j.range) : E) = _
  rw [← ha, map_mul, map_pow, commutatorPairing_mul_left, hsquare (c' x), mul_one,
    commutatorPairing_realUnit D c']
  by_cases hx : (x : ℝ) < 0
  · simp only [hx, if_true, and_true]
    exact (hpair m (c (-1)) u₀ v₀ hu₀ hv₀).trans hcomm
  · simp [hx]

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "Model" Y:arg => (Fin (realPointsDimension (Over.left (Grp.X Y))) → ℝ)
local notation "Chart" Y:arg => 𝓘(ℝ, Model Y)

local instance originalCartanCommutatorOver (Y : Grp (Over (Spec R))) : Y.X.left.Over (Spec R) :=
  ⟨Y.X.hom⟩
local instance originalCartanCommutatorGrp (Y : Grp (Over (Spec R))) :
    GrpObj (Y.X.left.asOver (Spec R)) := Y.grp
local instance originalCartanCommutatorTopology (Y : Grp (Over (Spec R))) :
    TopologicalSpace (S ⟶ Y.X) :=
  realPointsTopology Y.X.left
local instance originalCartanCommutatorSmooth (Y : Grp (Over (Spec R))) [h : Smooth Y.X.hom] :
    Smooth (Y.X.left ↘ Spec R) := h
local instance originalCartanCommutatorChartedSpace (Y : Grp (Over (Spec R)))
    [IsAffine Y.X.left] [Smooth Y.X.hom] :
    ChartedSpace (Model Y) (S ⟶ Y.X) := realPointsChartedSpace Y.X.left
local instance originalCartanCommutatorLieGroup (Y : Grp (Over (Spec R)))
    [IsAffine Y.X.left] [Smooth Y.X.hom] :
    LieGroup (Chart Y) ∞ (S ⟶ Y.X) := realPoints_lieGroup Y.X.left
local instance originalCartanCommutatorT2Space (Y : Grp (Over (Spec R)))
    [IsAffine Y.X.left] : T2Space (S ⟶ Y.X) :=
  realPoints_t2Space Y.X.left
local instance originalCartanCommutatorSmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩
local instance originalCartanCommutatorAlgClosure : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected (G.X.left ↘ Spec R)]
variable (P : Subobject G)
local notation "T[" Q "]" => (Q : Grp (Over (Spec R)))
local notation "𝔤" => GroupLieAlgebra (Chart G) (S ⟶ G.X)
local instance originalCartanCommutatorFiniteDimensional : FiniteDimensional ℝ 𝔤 :=
  inferInstanceAs (FiniteDimensional ℝ (Model G))

variable (hP : IsGeometricMaximalTorus ℝ ℂ G P) (hT : IsSplitTorus ℝ T[P])
  (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (S ⟶ G.X))
  (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom) (B : Subgroup (S ⟶ G.X))
  (hA : borelThetaIntersection θ B = subgroupSchemePoints G P S)
  (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
    {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
  {E W : Type*} [Group E] [TopologicalSpace E] [T2Space E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [ChartedSpace W E] [LieGroup 𝓘(ℝ, W) ∞ E]
  (C : RealCoveringGroup.AlgebraicDoubleCover (S ⟶ G.X) E)
  (hC : IsLieGroupDoubleCover (IG := Chart G) (IE := 𝓘(ℝ, W)) C)

local notation "A" => borelThetaIntersection θ B
local notation "K" => cartanFixedSubgroup θ
local notation "Kt" => C.preimage K
local notation "M" => compactCartanIntersection θ B

open scoped Classical IsMulCommutative MonoidAlgebra in
include ϑ hϑ hθ hA hc hC in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 80000 in
/-- ABPTV Lemma 3.10 for the original split Cartan. The characters are the
algebraic adjoint roots, the cocharacters are their algebraic coroots, and
the exponent is the ratio of the squared length of a long root to that of
the given root. The formula holds for arbitrary lifts in the given cover.

Blueprint: unitary_shimura.original_cartan_commutator
-/
theorem exists_original_cartan_commutator_eq_realHilbertSymbol
    [ConnectedSpace E] (hG : IsGeometricallyAlmostSimple ℝ ℂ G) :
    let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
    let : IsAffine (T[P]).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth (T[P]).X.hom := hT.smooth
    let : P.arrow.hom.hom.left.IsOver (Spec R) := ⟨Over.w P.arrow.hom.hom⟩
    ∃ (a : LieSubalgebra ℝ 𝔤) (ha : a.IsCartanSubalgebra)
      (htri : IsTriangularizable ℝ a 𝔤) (hkill : IsKilling ℝ 𝔤),
      let := ha
      let := htri
      let := hkill
      let : Module ℚ a := Module.compHom a (algebraMap ℚ ℝ)
      let : Module ℚ (Module.Dual ℝ a) := Module.compHom (Module.Dual ℝ a) (algebraMap ℚ ℝ)
      let Q := (IsKilling.rootSystem a).restrictScalarsRat
      ∃ (eA : GroupLieAlgebra (Chart T[P]) (S ⟶ (T[P]).X) ≃ₗ[ℝ] a)
        (χ : a.root → CharacterGroup R T[P]) (c : a.root → CocharacterGroup R T[P]),
        (∀ v, (eA v : 𝔤) = LieGroups.homLieDifferential
          (I := Chart T[P]) (J := Chart G)
          (show (S ⟶ (T[P]).X) →* (S ⟶ G.X) from
            ((yonedaGrp.map P.arrow).app (op S)).hom) v) ∧
        (∀ α v, characterTangentFunctional T[P] (χ α) v = α.1 (eA v)) ∧
        (∀ α, χ α ≠ (0 : T[P] ⟶ 𝔾ₘ R) ∧ ∃ X : 𝔤, X ≠ 0 ∧
          IsAlgebraicAdjointWeight G.X.left (T[P]).X.left P.arrow.hom.hom.left (χ α) X) ∧
        (∀ ξ : CharacterGroup R T[P], ξ ≠ (0 : T[P] ⟶ 𝔾ₘ R) →
          (∃ X : 𝔤, X ≠ 0 ∧
            IsAlgebraicAdjointWeight G.X.left (T[P]).X.left P.arrow.hom.hom.left ξ X) →
          ∃ α, χ α = ξ) ∧
        (∀ α, IsAlgebraicCoroot P.arrow (χ α) (c α)) ∧
        ∀ long : a.root,
          (∀ i, Q.RootForm (Q.root i) (Q.root i) ≤ Q.RootForm (Q.root long) (Q.root long)) →
          ∃ t : a.root → ℤ, (∀ i, (t i : ℚ) * relativeRootLength Q long i = 1) ∧
            let j := ((yonedaGrp.map P.arrow).app (op S)).hom
            ∀ (α : a.root) (b : S ⟶ (T[P]).X) (x : ℝˣ) (u v : E),
              C.proj u = j b → C.proj v = j (cocharacterRealMap (c α) x) →
              ⁅u, v⁆ = if (characterRealUnit (χ α) b : ℝ) < 0 ∧ (x : ℝ) < 0
                then C.z ^ t α else 1 := by
  classical
  let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
  let : IsAffine (T[P]).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : Smooth (T[P]).X.hom := hT.smooth
  let : Smooth ((T[P]).X.left ↘ Spec R) := hT.smooth
  let : P.arrow.hom.hom.left.IsOver (Spec R) := ⟨Over.w P.arrow.hom.hom⟩
  let : IsMonHom (P.arrow.hom.hom.left.asOver (Spec R)) :=
    inferInstanceAs (IsMonHom P.arrow.hom.hom)
  let : Smooth (G.X.left ↘ Spec R) := ‹Smooth G.X.hom›
  let : IsTopologicalGroup E := topologicalGroup_of_lieGroup 𝓘(ℝ, W) ∞
  let : IsTopologicalGroup (S ⟶ G.X) := topologicalGroup_of_lieGroup (Chart G) ∞
  let : CompactSpace K :=
    cartanFixedSubgroup_compactSpace_of_compact_realForm G.X.left ϑ.hom.hom θ hθ hc
  have hgeometry := exists_original_metaplectic_root_criterion (E := E) (W := W)
    G P hP hT ϑ hϑ θ hθ B hA hc C hC hG
  dsimp only at hgeometry
  obtain ⟨nA, nK, cA, cK, hcharts⟩ := hgeometry
  let := cA
  let := cK
  obtain ⟨hLA, hLK, hcomp, hcartan⟩ := hcharts
  let := hLA
  let := hLK
  let := hcomp
  obtain ⟨a, ha, hs, hsi, hrad, hroots⟩ := hcartan
  let := ha
  let := hrad
  obtain ⟨φ, rot, χ, c, f, F, hR, hχ, hχall, hcoroot, hdc, hf, hdf, hF, hd, hi, _,
    hnotG2, hG2, eA, heA, hχd, _, _⟩ := hroots
  let := hR.2.2.2.2.1
  let := isSimple_realLie_of_geometricallyAlmostSimple G hG
  refine ⟨a, ha, hR.2.2.2.2.1, inferInstance, eA, χ, c, heA, hχd, ?_, hχall, hcoroot, ?_⟩
  · intro α
    exact ⟨(hχ α).1, φ α sl2E,
      (sl2Hom_imageTriple (φ α) ((hR.2.2.2.2.2 α).1.2.1)).e_ne_zero, (hχ α).2⟩
  dsimp only
  intro long hmax
  let : Module ℚ a := Module.compHom a (algebraMap ℚ ℝ)
  let : Module ℚ (Module.Dual ℝ a) := Module.compHom (Module.Dual ℝ a) (algebraMap ℚ ℝ)
  let Qr := IsKilling.rootSystem a
  let Q := Qr.restrictScalarsRat
  let : Nonempty a.root := ⟨long⟩
  let : Q.IsIrreducible := rationalRootPairing_isIrreducible Qr
  obtain ⟨t, ht⟩ := exists_integral_relativeRootLength_reciprocal Q long hmax
  refine ⟨t, ht, ?_⟩
  intro α b x u v hu hv
  let j : (S ⟶ (T[P]).X) →* (S ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op S)).hom
  let : CommGroup (S ⟶ (T[P]).X) := { (inferInstance : Group (S ⟶ (T[P]).X)) with
    mul_comm := realPoints_mul_comm T[P] hT }
  let N := (powMonoidHom (α := S ⟶ (T[P]).X) 2).ker
  have hN (p : S ⟶ (T[P]).X) : p ∈ N ↔ p ^ 2 = 1 := Iff.rfl
  have hMN := originalCompactCartan_eq_map_squareOne_of_involution G P hP.1 hT
    ϑ hϑ θ hθ B hA N hN
  obtain ⟨m, p, _, _, hfactor, _, _⟩ :=
    exists_continuous_splitTorus_cartan_factors T[P] hT N hN
  obtain ⟨w, hw⟩ :=
    (mem_connectedComponent_one_iff_exists_square T[P] hT _).mp (p b).property
  let d : S ⟶ (T[P]).X := m b
  have hdw : d * w ^ 2 = b := by rw [hw]; exact hfactor b
  have hdM : j d ∈ M := hMN.symm ▸ ⟨d, (m b).property, rfl⟩
  obtain ⟨r, hr⟩ := C.surjective (j d)
  let r₀ : C.preimage M := ⟨r, by
    change C.proj r ∈ M
    rw [hr]
    exact hdM⟩
  let s₀ := prescribedRootElements hR α
  have hs₀ : C.proj (s₀ : E) = j (cocharacterRealMap (c α) (-1)) :=
    proj_prescribedRootElements_eq_cocharacter_neg_one G T[P] P.arrow hR
      α (c α) (hdc α) (f α) (hf α) (hdf α)
  apply commutatorElement_eq_of_square_factors C j (characterRealUnitHom T[P] (χ α))
    (cocharacterRealMap (c α)) (t α) b d w hdw x u v r s₀ hu hv hr hs₀
  let ε : ℝ := characterRealUnit (χ α) d
  have hεsq : ε ^ 2 = 1 := by
    change ((characterRealUnitHom T[P] (χ α) d : ℝˣ) : ℝ) ^ 2 = 1
    rw [← Units.val_pow_eq_pow_val, ← map_pow, (hN d).mp (m b).property, map_one]
    rfl
  have hε : ε = 1 ∨ ε = -1 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hεsq.trans (one_pow 2).symm) with h | h
    · exact Or.inl h
    · exact Or.inr h
  have hweight := (lieAdjoint_weight_iff_dualNumber_conjugation
    G.X.left (T[P]).X.left P.arrow.hom.hom.left hT (χ α) (φ α sl2E)).mpr (hχ α).2 d
  have hweight' : LieGroups.lieAdjoint (I := Chart G) (C.proj (r₀ : E)) (φ α sl2E) =
      ε • φ α sl2E := by
    rw [show C.proj (r₀ : E) = j d from hr]
    exact hweight
  have hrot := normalizedRootRotation_conj_of_upper_root_sign hR hC.isTopologicalDoubleCover
    hi r₀ α ε hε hweight' Real.pi
  have hmeta :
      IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := 𝓘(ℝ, W))
        sl2DoubleCover (F α) ↔ ¬ (2 : ℤ) ∣ t α := by
    apply metaplectic_iff_odd_reciprocal_of_root_criterion Q Qr (Equiv.refl _)
      (fun i k ↦ (rationalRootPairing_pairingIn Qr i k).symm) long α hmax (t α) (ht α)
    by_cases h : Qr.IsG2
    · exact ⟨fun _ ↦ Or.inl h, fun _ ↦ hG2 h α⟩
    · have hn := Qr.not_isG2_iff_isNotG2.mp h
      simpa only [h, false_or, Equiv.refl_apply] using hnotG2 hn α
  have hsq : (s₀ : E) ^ 2 = C.z ^ t α := by
    have hz : C.z ^ (2 : ℤ) = 1 := by rw [zpow_two, C.z_mul_z]
    have hmetasq := prescribedRootElements_sq_eq_kernel_iff_isMetaplectic hR
      hC.isTopologicalDoubleCover hi f hf hdf F hd hF α
    rw [zpow_eq_zpow_emod (t α) hz]
    by_cases h : (2 : ℤ) ∣ t α
    · rw [Int.emod_eq_zero_of_dvd h, zpow_zero]
      have hker : C.proj ((s₀ : E) ^ 2) = 1 := by
        rw [map_pow, hs₀, ← map_pow, ← map_pow]
        simp [pow_two]
      rcases (C.kernel_iff _).mp hker with h₁ | h₂
      · exact h₁
      · exact ((hmeta.mp (hmetasq.mp (Subtype.ext h₂))) h).elim
    · have hmod : t α % 2 = 1 := by omega
      rw [hmod, zpow_one]
      exact congrArg (fun k : C.preimage M ↦ (k : E)) (hmetasq.mpr (hmeta.mpr h))
  change ⁅r, (s₀ : E)⁆ = if ε < 0 then C.z ^ t α else 1
  rcases hε with he | he
  · have hconj : r * (s₀ : E) * r⁻¹ = s₀ := by
      rw [if_pos he] at hrot
      exact hrot
    rw [he, if_neg (by norm_num : ¬ (1 : ℝ) < 0), commutatorElement_def, hconj,
      mul_inv_cancel]
  · have hn : ε ≠ 1 := by rw [he]; norm_num
    rw [if_neg hn] at hrot
    have hreversal : (rot α (-Real.pi) : E) = (s₀ : E)⁻¹ :=
      congrArg (fun k : C.preimage K ↦ (k : E)) ((hR.2.2.2.2.2 α).2.1.map_neg Real.pi)
    have hconj : r * (s₀ : E) * r⁻¹ = (s₀ : E)⁻¹ := hrot.trans hreversal
    rw [he, if_pos (by norm_num : (-1 : ℝ) < 0), commutatorElement_def, hconj,
      ← pow_two, inv_pow, hsq, ← inv_zpow]
    rw [inv_eq_of_mul_eq_one_right C.z_mul_z]

end Langlands.RealCoveringGroups
