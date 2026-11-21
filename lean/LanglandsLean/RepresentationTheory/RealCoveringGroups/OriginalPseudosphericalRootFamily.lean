import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicEndpointParity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicRootHomomorphisms
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedLieStructure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AffineCorootEndpoint
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicCartanCoroot
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedRootRotationExistence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalTypes
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneLiftedRotations
import Mathlib.Algebra.Lie.Weights.IsSimple
import Mathlib.LinearAlgebra.RootSystem.BaseExists
import Mathlib.Analysis.Matrix.Normed

/-! # Pseudospherical types for the original split Cartan -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "Model" Y:arg => (Fin (realPointsDimension (Over.left (Grp.X Y))) → ℝ)
local notation "Chart" Y:arg => 𝓘(ℝ, Model Y)

local instance originalPseudosphericalOver (Y : Grp (Over (Spec R))) : Y.X.left.Over (Spec R) :=
  ⟨Y.X.hom⟩
local instance originalPseudosphericalGrp (Y : Grp (Over (Spec R))) :
    GrpObj (Y.X.left.asOver (Spec R)) := Y.grp
local instance originalPseudosphericalTopology (Y : Grp (Over (Spec R))) :
    TopologicalSpace (S ⟶ Y.X) :=
  realPointsTopology Y.X.left
local instance originalPseudosphericalSmooth (Y : Grp (Over (Spec R))) [h : Smooth Y.X.hom] :
    Smooth (Y.X.left ↘ Spec R) := h
local instance originalPseudosphericalChartedSpace (Y : Grp (Over (Spec R)))
    [IsAffine Y.X.left] [Smooth Y.X.hom] :
    ChartedSpace (Model Y) (S ⟶ Y.X) := realPointsChartedSpace Y.X.left
local instance originalPseudosphericalLieGroup (Y : Grp (Over (Spec R)))
    [IsAffine Y.X.left] [Smooth Y.X.hom] :
    LieGroup (Chart Y) ∞ (S ⟶ Y.X) := realPoints_lieGroup Y.X.left
local instance originalPseudosphericalT2Space (Y : Grp (Over (Spec R)))
    [IsAffine Y.X.left] : T2Space (S ⟶ Y.X) :=
  realPoints_t2Space Y.X.left
local instance originalPseudosphericalSmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩
local instance originalPseudosphericalAlgClosure : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected (G.X.left ↘ Spec R)]
variable (P : Subobject G)
local notation "T[" Q "]" => (Q : Grp (Over (Spec R)))
local notation "𝔤" => GroupLieAlgebra (Chart G) (S ⟶ G.X)
local instance originalPseudosphericalFiniteDimensional : FiniteDimensional ℝ 𝔤 :=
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

include hT ϑ hϑ hθ hA hc hC in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6000000 in
/-- Construction of the normalized algebraic root homomorphisms and their prescribed
lifts for a split algebraic Cartan. -/
theorem exists_original_pseudospherical_root_data :
    let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
    let : IsAffine (T[P]).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth (T[P]).X.hom := hT.smooth
    let : P.arrow.hom.hom.left.IsOver (Spec R) := ⟨Over.w P.arrow.hom.hom⟩
    let J : (S ⟶ (T[P]).X) →* (S ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op S)).hom
    ∃ (nA nK : ℕ) (cA : ChartedSpace (Fin nA → ℝ) A) (cK : ChartedSpace (Fin nK → ℝ) Kt),
      let := cA
      let := cK
      let IA := 𝓘(ℝ, Fin nA → ℝ)
      let IK := 𝓘(ℝ, Fin nK → ℝ)
      ∃ (hLA : LieGroup IA ∞ A) (hLK : LieGroup IK ∞ Kt) (hcomp : CompactSpace Kt),
        let := hLA
        let := hLK
        let := hcomp
        ∃ (a : LieSubalgebra ℝ 𝔤) (ha : a.IsCartanSubalgebra)
          (hs : ContMDiff (Chart G) (Chart G) ∞ θ)
          (hsi : ContMDiff (Chart G) (Chart G) ∞ θ.symm)
          (eA : GroupLieAlgebra (Chart T[P]) (S ⟶ (T[P]).X) ≃ₗ[ℝ] a),
          let := ha
          ContMDiff IK (Chart G) ∞ (C.proj.comp (Kt).subtype) ∧
          HasCentralRadical ℝ 𝔤 ∧
          (cartanForm (derivedLieEquiv (mulAutDifferential θ hs hsi))).toQuadraticMap.PosDef ∧
          (∀ x : a, mulAutDifferential θ hs hsi (x : 𝔤) = -(x : 𝔤)) ∧
          (∀ v, (eA v : 𝔤) = LieGroups.homLieDifferential (I := Chart T[P]) (J := Chart G) J v) ∧
          ∃ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤) (rot : a.root → ℝ → Kt)
            (χ : a.root → CharacterGroup R T[P]) (c : a.root → CocharacterGroup R T[P])
            (f : a.root → RealCoveringGroup.RealSL 2 →* (S ⟶ G.X))
            (F : a.root → (Sl2UniversalCover ⧸ sl2FourPiSubgroup) →* E),
            IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA) C B K M θ hs hsi a φ rot ∧
            (∀ α, χ α ≠ (0 : T[P] ⟶ 𝔾ₘ R) ∧
              IsAlgebraicAdjointWeight G.X.left (T[P]).X.left P.arrow.hom.hom.left (χ α) (φ α sl2E)) ∧
            (∀ ξ : CharacterGroup R T[P], ξ ≠ (0 : T[P] ⟶ 𝔾ₘ R) →
              (∃ X : 𝔤, X ≠ 0 ∧
                IsAlgebraicAdjointWeight G.X.left (T[P]).X.left P.arrow.hom.hom.left ξ X) →
              ∃ α, χ α = ξ) ∧
            (∀ α v, characterTangentFunctional T[P] (χ α) v = α.1 (eA v)) ∧
            (∀ α, IsAlgebraicCoroot P.arrow (χ α) (c α)) ∧
            (∀ α, @Eq (Model G) (mfderiv 𝓘(ℝ, ℝ) (Chart G) (cocharacterRealMap (c α ≫ P.arrow))
              (1 : ℝˣ) (1 : ℝ)) (φ α sl2H)) ∧
            (∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) ∞ (f α)) ∧
            (∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
              @Eq (Model G) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) (f α) 1 X)
                (φ α (sl2TangentLieEquiv X))) ∧
            (∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, W) ∞ (F α)) ∧
            ∀ α, C.proj.comp (F α) = (f α).comp sl2DoubleCover.proj := by
  classical
  let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
  let : IsAffine (T[P]).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : Smooth (T[P]).X.hom := hT.smooth
  let : Smooth ((T[P]).X.left ↘ Spec R) := hT.smooth
  let : P.arrow.hom.hom.left.IsOver (Spec R) := ⟨Over.w P.arrow.hom.hom⟩
  let : IsMonHom (P.arrow.hom.hom.left.asOver (Spec R)) :=
    inferInstanceAs (IsMonHom P.arrow.hom.hom)
  let : IsAlgebraicGroup G.X.left (Spec R) :=
    { toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := inferInstance }
      toLocallyOfFiniteType := inferInstance }
  let : TopologicalSpace (points ℝ G.X.left ℝ) := realPointsTopology G.X.left
  let : ChartedSpace (Model G) (points ℝ G.X.left ℝ) := realPointsChartedSpace G.X.left
  let : LieGroup (Chart G) ∞ (points ℝ G.X.left ℝ) := realPoints_lieGroup G.X.left
  let : TopologicalSpace (points ℝ (T[P]).X.left ℝ) := realPointsTopology (T[P]).X.left
  let : ChartedSpace (Model T[P]) (points ℝ (T[P]).X.left ℝ) := realPointsChartedSpace (T[P]).X.left
  let : LieGroup (Chart T[P]) ∞ (points ℝ (T[P]).X.left ℝ) := realPoints_lieGroup (T[P]).X.left
  let : IsTopologicalGroup (S ⟶ G.X) := topologicalGroup_of_lieGroup (Chart G) ∞
  let : IsTopologicalGroup E := topologicalGroup_of_lieGroup 𝓘(ℝ, W) ∞
  have hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)) := hC.isTopologicalDoubleCover
  let : CompactSpace K :=
    cartanFixedSubgroup_compactSpace_of_compact_realForm G.X.left ϑ.hom.hom θ hθ hc
  let hcomp : CompactSpace Kt := preimage_compactSpace C K hp
  let := hcomp
  obtain ⟨nK, cK, hLK, hk, _⟩ := exists_lieGroup_cartanFixedSubgroup G ϑ hϑ θ hθ
  let := cK
  let := hLK
  let VK := Fin nK → ℝ
  let cKt := coverPreimageChartedSpace (V := VK) C K hp
  let := cKt
  let hLKt := coverPreimage_lieGroup (V := VK) C K hp
  let := hLKt
  let IK := 𝓘(ℝ, VK)
  let : Finite (C.proj.comp (Kt).subtype).ker := preimage_proj_comp_ker_finite C K
  have hi : ContMDiff IK (Chart G) ∞ (C.proj.comp (Kt).subtype) :=
    hk.comp (coverPreimage_proj_isLocalDiffeomorph (V := VK) C K hp).contMDiff
  obtain ⟨nA, cA, hLA, hj, _, hinj, eG, eA, dθ, heG, heA, hdθ, _, hpos, hrad, hneg,
    hCartan, htri, hroots, hweight, _⟩ :=
    exists_splitCartan_lie_comparison (W := Model G) G P hP hT ϑ hϑ θ hθ B hA hc
  let := cA
  let := hLA
  let := hrad
  let IA := 𝓘(ℝ, Fin nA → ℝ)
  let a := (LieGroups.homLieHom (A).subtype hj).range
  let := hCartan
  let := htri
  have hLie : IsSubgroupLieAlgebra (I := Chart G) (IS := IA) A a := ⟨hj, hinj 1, rfl⟩
  let k := ϑ.hom.hom.left
  let : k.IsOver (Spec R) := ⟨Over.w ϑ.hom.hom⟩
  let : IsMonHom (k.asOver (Spec R)) := inferInstanceAs (IsMonHom ϑ.hom.hom)
  have hs : ContMDiff (Chart G) (Chart G) ∞ θ := by
    rw [show (θ : (S ⟶ G.X) → (S ⟶ G.X)) = realPointsMap k from funext hθ]
    exact contMDiff_realPointsMap G.X.left k
  have hinv : Function.Involutive θ := by
    intro x
    rw [hθ, hθ, Category.assoc, ← Grp.comp_hom_hom, hϑ, Grp.id_hom_hom, Category.comp_id]
  have hsi : ContMDiff (Chart G) (Chart G) ∞ θ.symm := by
    rw [show (θ.symm : (S ⟶ G.X) → (S ⟶ G.X)) = θ from funext (fun x ↦
      θ.injective ((θ.apply_symm_apply x).trans (hinv x).symm))]
    exact hs
  have hθder : mulAutDifferential θ hs hsi = dθ := LieEquiv.ext fun x ↦ (hdθ x).symm
  have hpos' :
      (cartanForm (derivedLieEquiv (mulAutDifferential θ hs hsi))).toQuadraticMap.PosDef := by
    rw [hθder]
    exact hpos
  have hneg' (x : a) : mulAutDifferential θ hs hsi (x : 𝔤) = -(x : 𝔤) := by
    rw [hθder]
    exact hneg x
  have hG_id (x : 𝔤) : eG x = x := by
    rw [heG, mfderiv_id]
    rfl
  have hG_symm (x : 𝔤) : eG.symm x = x :=
    (hG_id (eG.symm x)).symm.trans (eG.apply_symm_apply x)
  let J : (S ⟶ (T[P]).X) →* (S ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op S)).hom
  have hJ : ContMDiff (Chart T[P]) (Chart G) ∞ J :=
    contMDiff_realPointsMap (T[P]).X.left P.arrow.hom.hom.left
  have hχ_exists (α : a.root) :
      ∃ χ : CharacterGroup R T[P],
        (χ ≠ (0 : T[P] ⟶ 𝔾ₘ R) ∧ ∃ X : 𝔤, X ≠ 0 ∧
          IsAlgebraicAdjointWeight G.X.left (T[P]).X.left P.arrow.hom.hom.left χ X) ∧
        (fun x : a ↦ mvfderiv (Chart T[P]) (fun t ↦ (characterRealUnit χ t : ℝ)) 1
          (eA.symm x)) = (α.1 : a → ℝ) := by
    exact hroots.surjOn
      ⟨show (α.1 : a → ℝ) ≠ 0 from a.isNonZero_coe_root α, α.1.genWeightSpace_ne_bot⟩
  choose χ hχroot hχd using hχ_exists
  have hχd' (α : a.root) (v : GroupLieAlgebra (Chart T[P]) (S ⟶ (T[P]).X)) :
      characterTangentFunctional T[P] (χ α) v = α.1 (eA v) := by
    simpa only [characterTangentFunctional, ContinuousLinearMap.coe_coe, eA.symm_apply_apply]
      using congrFun (hχd α) (eA v)
  have hχall (ξ : CharacterGroup R T[P]) (hne : ξ ≠ (0 : T[P] ⟶ 𝔾ₘ R))
      (hξ : ∃ X : 𝔤, X ≠ 0 ∧
        IsAlgebraicAdjointWeight G.X.left (T[P]).X.left P.arrow.hom.hom.left ξ X) :
      ∃ α, χ α = ξ := by
    have hx := hroots.mapsTo ⟨hne, hξ⟩
    let α : a.root := ⟨⟨_, hx.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.1⟩⟩
    exact ⟨α, hroots.injOn (hχroot α) ⟨hne, hξ⟩ (hχd α)⟩
  have hRange := range_mfderiv_preimage_cartanFixedSubgroup θ C hs hsi hp hi
  have hex (α : a.root) :
      ∃ (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤) (rot : ℝ → Kt)
        (c : CocharacterGroup R T[P]) (f : RealCoveringGroup.RealSL 2 →* (S ⟶ G.X))
        (F : (Sl2UniversalCover ⧸ sl2FourPiSubgroup) →* E),
        IsNormalizedRootHom (IG := Chart G) (IC := IK) a (C.proj.comp (Kt).subtype) θ hs hsi α φ ∧
        IsNormalizedRootRotation (IG := Chart G) (IK := IK) (C.proj.comp (Kt).subtype) φ rot ∧
        (rot Real.pi : E) ∈ C.preimage M ∧
        IsAlgebraicCoroot P.arrow (χ α) c ∧
        @Eq (Model G) (mfderiv 𝓘(ℝ, ℝ) (Chart G) (cocharacterRealMap (c ≫ P.arrow))
          (1 : ℝˣ) (1 : ℝ)) (φ sl2H) ∧
        ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) ∞ f ∧
        (∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
          @Eq (Model G) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) f 1 X)
            (φ (sl2TangentLieEquiv X))) ∧
        ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, W) ∞ F ∧ C.proj.comp F = f.comp sl2DoubleCover.proj := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hcExists, _⟩ :=
      existsUnique_algebraicCoroot_and_mfderiv_eq_of_geometricMaximality
        G P hP hT ϑ hϑ θ hθ B hA hc (χ α) (hχroot α)
    obtain ⟨c, hc', _⟩ := hcExists
    obtain ⟨φ, hφ, hd, hE, hτ⟩ :=
      exists_normalized_algebraicRootHom G P hP hT ϑ hϑ θ hθ B hA hc (χ α) (hχroot α) c hc'
    have hcSmooth : ContMDiff 𝓘(ℝ, ℝ) (Chart T[P]) ∞ (cocharacterRealMap c) :=
      contMDiff_cocharacterRealMap (T[P]).X.left c
    let v := mfderiv 𝓘(ℝ, ℝ) (Chart T[P]) (cocharacterRealMap c) (1 : ℝˣ) (1 : ℝ)
    have hchain := mfderiv_comp_apply_of_eq (1 : ℝˣ) (hJ.mdifferentiableAt (by simp))
      (hcSmooth.mdifferentiableAt (by simp)) (map_one (cocharacterRealMap c)) (1 : ℝ)
    change @Eq (Model G) (mfderiv 𝓘(ℝ, ℝ) (Chart G) (cocharacterRealMap (c ≫ P.arrow))
      (1 : ℝˣ) (1 : ℝ)) _ at hchain
    have hH : φ sl2H ∈ a := by
      have hv := (heA v).trans hchain.symm
      exact (hd.trans hv.symm) ▸ (eA v).property
    have hτ' (X) : φ (sl2NegativeTranspose X) = mulAutDifferential θ hs hsi (φ X) := hτ X
    have hE' : φ sl2E ∈ LieModule.weightSpace 𝔤 (α.1 : a → ℝ) := by
      apply (LieModule.mem_weightSpace _ _).mpr
      intro x
      obtain ⟨v, hv⟩ := eA.surjective x
      subst x
      change ⁅(eA v : 𝔤), φ sl2E⁆ = α.1 (eA v) • φ sl2E
      exact (congrArg (fun Y : 𝔤 ↦ ⁅Y, φ sl2E⁆) (heA v)).trans
        ((hE v).trans (congrArg (· • φ sl2E) (hχd' α v)))
    have hZ : normalizedRootGenerator φ ∈
        LinearMap.range (mfderiv IK (Chart G) (C.proj.comp (Kt).subtype) 1).toLinearMap := by
      rw [show LinearMap.range (mfderiv IK (Chart G) (C.proj.comp (Kt).subtype) 1).toLinearMap = _
        from hRange]
      apply (mem_fixedLieSubalgebra (L := 𝔤) _ _).mpr
      simpa only [sl2NegativeTranspose_compactGenerator, normalizedRootGenerator] using
        (hτ' sl2CompactGenerator).symm
    obtain ⟨rot, hrot, _⟩ := exists_unique_normalizedRootRotation_of_mem_range
      (C.proj.comp (Kt).subtype) hi φ hZ
    obtain ⟨f, ⟨hf, hdf⟩, _⟩ := existsUnique_rankOneHom_of_algebraicGroup G.X.left φ
    obtain ⟨F, hF, hproj, _⟩ := exists_smooth_rankOneLift_with_rotation C hC f hf
    have hm := IsNormalizedRootRotation.pi_mem_preimage_compactCartanIntersection
      G.X.left P c θ B hA.symm hs hsi φ hτ' f hf hdf hd.symm C rot hrot hi
    exact ⟨φ, rot, c, f, F, ⟨hi, hφ, hH, hE', hZ, hτ'⟩, hrot, hm, hc', hd.symm, hf, hdf, hF, hproj⟩
  choose φ rot c f F hφ hrot hm hcoroot hd hf hdf hF hproj using hex
  have hχ (α : a.root) :
      IsAlgebraicAdjointWeight G.X.left (T[P]).X.left P.arrow.hom.hom.left (χ α) (φ α sl2E) := by
    have hw : φ α sl2E ∈ rootSpace a (α.1 : a → ℝ) :=
      weightSpace_le_genWeightSpace 𝔤 _ (hφ α).2.2.2.1
    have h := (hweight (χ α) (φ α sl2E)).mp (by
      change φ α sl2E ∈ rootSpace a (fun x : a ↦ mvfderiv (Chart T[P])
        (fun t ↦ (characterRealUnit (χ α) t : ℝ)) 1 (eA.symm x))
      rw [hχd α]
      exact hw)
    exact (hG_symm (φ α sl2E)) ▸ h
  exact ⟨nA, nK, cA, cKt, hLA, hLKt, hcomp, a, hCartan, hs, hsi, eA.toLinearEquiv,
    hi, hrad, hpos', hneg', heA, φ, rot, χ, c, f, F,
    ⟨rfl, rfl, hinv, hLie, htri, fun α ↦ ⟨hφ α, hrot α, hm α⟩⟩,
    fun α ↦ ⟨(hχroot α).1, hχ α⟩, hχall, hχd', hcoroot, hd, hf, hdf, hF, hproj⟩

open scoped Classical IsMulCommutative MonoidAlgebra commutatorElement in
include ϑ hϑ hθ hA hc hC in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The commutator formula for the prescribed endpoints on the original split Cartan.

Blueprint: unitary_shimura.original_cartan_rank_one_calculations
-/
theorem exists_original_prescribedRootElements_commutator :
    let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
    let : IsAffine (T[P]).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth (T[P]).X.hom := hT.smooth
    let : P.arrow.hom.hom.left.IsOver (Spec R) := ⟨Over.w P.arrow.hom.hom⟩
    let D := C.preimage M
    let p := preimageCover C M
    ∃ (nA nK : ℕ) (cA : ChartedSpace (Fin nA → ℝ) A) (cK : ChartedSpace (Fin nK → ℝ) Kt),
      let := cA
      let := cK
      let IA := 𝓘(ℝ, Fin nA → ℝ)
      let IK := 𝓘(ℝ, Fin nK → ℝ)
      ∃ (hLA : LieGroup IA ∞ A) (hLK : LieGroup IK ∞ Kt) (hcomp : CompactSpace Kt),
        let := hLA
        let := hLK
        let := hcomp
        ∃ (a : LieSubalgebra ℝ 𝔤) (ha : a.IsCartanSubalgebra)
          (hs : ContMDiff (Chart G) (Chart G) ∞ θ)
          (hsi : ContMDiff (Chart G) (Chart G) ∞ θ.symm),
          let := ha
          ∃ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤) (rot : a.root → ℝ → Kt)
            (χ : a.root → CharacterGroup R T[P]) (c : a.root → CocharacterGroup R T[P])
            (f : a.root → RealCoveringGroup.RealSL 2 →* (S ⟶ G.X))
            (F : a.root → (Sl2UniversalCover ⧸ sl2FourPiSubgroup) →* E)
            (hR : IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA)
              C B K M θ hs hsi a φ rot),
            let m := prescribedRootElements hR
            let metaplectic α := IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := 𝓘(ℝ, W))
              sl2DoubleCover (F α)
            (∀ α, χ α ≠ (0 : T[P] ⟶ 𝔾ₘ R) ∧
              IsAlgebraicAdjointWeight G.X.left (T[P]).X.left P.arrow.hom.hom.left (χ α) (φ α sl2E)) ∧
            (∀ ξ : CharacterGroup R T[P], ξ ≠ (0 : T[P] ⟶ 𝔾ₘ R) →
              (∃ X : 𝔤, X ≠ 0 ∧
                IsAlgebraicAdjointWeight G.X.left (T[P]).X.left P.arrow.hom.hom.left ξ X) →
              ∃ α, χ α = ξ) ∧
            (∀ α, IsAlgebraicCoroot P.arrow (χ α) (c α)) ∧
            (∀ α, @Eq (Model G) (mfderiv 𝓘(ℝ, ℝ) (Chart G) (cocharacterRealMap (c α ≫ P.arrow))
              (1 : ℝˣ) (1 : ℝ)) (φ α sl2H)) ∧
            (∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) ∞ (f α)) ∧
            (∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
              @Eq (Model G) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) (f α) 1 X)
                (φ α (sl2TangentLieEquiv X))) ∧
            (∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, W) ∞ (F α)) ∧
            (∀ α, C.proj.comp (F α) = (f α).comp sl2DoubleCover.proj) ∧
            (∀ (α β : a.root) (n : ℤ),
              (c β).hom.hom ≫ (χ α).hom.hom = (𝟙 (multiplicativeGroup R)) ^ n →
              ⁅m α, m β⁆ = if metaplectic α ∧ metaplectic β then p.z ^ n else 1) := by
  classical
  let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
  let : IsAffine (T[P]).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : Smooth (T[P]).X.hom := hT.smooth
  let : P.arrow.hom.hom.left.IsOver (Spec R) := ⟨Over.w P.arrow.hom.hom⟩
  let : Smooth (G.X.left ↘ Spec R) := ‹Smooth G.X.hom›
  let : Smooth ((T[P]).X.left ↘ Spec R) := hT.smooth
  let : IsMonHom (P.arrow.hom.hom.left.asOver (Spec R)) :=
    inferInstanceAs (IsMonHom P.arrow.hom.hom)
  let : TopologicalSpace (points ℝ G.X.left ℝ) := realPointsTopology G.X.left
  let : ChartedSpace (Model G) (points ℝ G.X.left ℝ) := realPointsChartedSpace G.X.left
  let : LieGroup (Chart G) ∞ (points ℝ G.X.left ℝ) := realPoints_lieGroup G.X.left
  let : TopologicalSpace (points ℝ (T[P]).X.left ℝ) := realPointsTopology (T[P]).X.left
  let : ChartedSpace (Model T[P]) (points ℝ (T[P]).X.left ℝ) := realPointsChartedSpace (T[P]).X.left
  let : LieGroup (Chart T[P]) ∞ (points ℝ (T[P]).X.left ℝ) := realPoints_lieGroup (T[P]).X.left
  let : IsAlgebraicGroup G.X.left (Spec R) :=
    { toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := inferInstance }
      toLocallyOfFiniteType := inferInstance }
  let : CompactSpace K :=
    cartanFixedSubgroup_compactSpace_of_compact_realForm G.X.left ϑ.hom.hom θ hθ hc
  let : IsTopologicalGroup (S ⟶ G.X) := topologicalGroup_of_lieGroup (Chart G) ∞
  let : IsTopologicalGroup E := topologicalGroup_of_lieGroup 𝓘(ℝ, W) ∞
  have hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)) := hC.isTopologicalDoubleCover
  let : Finite M := (compactCartanIntersection_finite_and_sq_eq_one G P hP.1 hT θ B hA).1
  let : Finite (C.preimage M) := finite_preimage_of_finite C M
  let J : (S ⟶ (T[P]).X) →* (S ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op S)).hom
  have hrange : A = J.range := hA
  have hcomm (x y : A) : Commute (x : S ⟶ G.X) (y : S ⟶ G.X) := by
    obtain ⟨p, hp⟩ := (show (x : S ⟶ G.X) ∈ J.range from hrange ▸ x.property)
    obtain ⟨q, hq⟩ := (show (y : S ⟶ G.X) ∈ J.range from hrange ▸ y.property)
    rw [← hp, ← hq]
    exact (show Commute p q from realPoints_mul_comm T[P] hT p q).map J
  obtain ⟨nA, nK, cA, cK, hLA, hLK, hcomp, a, ha, hs, hsi, eA, hi, hrad, hpos, hneg, heA,
    φ, rot, χ, c, f, F, hR, hχ, hχall, hχd, hcoroot, hd, hf, hdf, hF, hproj⟩ :=
    exists_original_pseudospherical_root_data G P hP hT ϑ hϑ θ hθ B hA hc C hC
  let := cA
  let := cK
  let := hLA
  let := hLK
  let := hcomp
  let := ha
  let := hrad
  let := hR.2.2.2.2.1
  let IA := 𝓘(ℝ, Fin nA → ℝ)
  let IK := 𝓘(ℝ, Fin nK → ℝ)
  let m := prescribedRootElements hR
  let metaplectic α := IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := 𝓘(ℝ, W))
    sl2DoubleCover (F α)
  refine ⟨nA, nK, cA, cK, hLA, hLK, hcomp, a, ha, hs, hsi, φ, rot, χ, c, f, F, hR,
    hχ, hχall, hcoroot, hd, hf, hdf, hF, hproj, ?_⟩
  intro α β n hn
  have hm : C.proj (m β : E) = J (cocharacterRealMap (c β) (-1)) := by
    have h := (hR.2.2.2.2.2 β).2.1.project_pi_eq_map_neg_one
      (hR.2.2.2.2.2 β).1.1 (f β) (hf β) (hdf β)
    change C.proj (m β : E) = f β (-1) at h
    exact h.trans (map_neg_one_eq_cocharacter_of_differential G.X.left (c β ≫ P.arrow)
      (φ β) (f β) (hf β) (hdf β) (hd β))
  apply commutatorElement_prescribedRootElements hR hp hi f hf hdf F hproj hF hneg hcomm
    α β (χ α) (c β) n hn
  rw [hm]
  exact (lieAdjoint_weight_iff_dualNumber_conjugation G.X.left (T[P]).X.left
    P.arrow.hom.hom.left hT (χ α) (φ α sl2E)).mpr (hχ α).2 (cocharacterRealMap (c β) (-1))

end Langlands.RealCoveringGroups
