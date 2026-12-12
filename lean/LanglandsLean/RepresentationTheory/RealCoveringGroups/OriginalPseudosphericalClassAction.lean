import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealGroupPointStructures
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPseudosphericalRootFamily
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalClassAction

/-! # The quotient-character action for the original split Cartan -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "Model" Y:arg => (Fin (realPointsDimension (Over.left (Grp.X Y))) → ℝ)
local notation "Chart" Y:arg => 𝓘(ℝ, Model Y)

abbrev originalActionAssemblyOver := fun Y ↦ @RealGroupPoints.over Y
abbrev originalActionAssemblyGrp := fun Y ↦ @RealGroupPoints.groupObject Y
abbrev originalActionAssemblyTopology := fun Y ↦ @RealGroupPoints.topology Y
abbrev originalActionAssemblySmooth := fun Y ↦ @RealGroupPoints.smooth Y
abbrev originalActionAssemblyChartedSpace := fun Y ↦ @RealGroupPoints.charts Y
abbrev originalActionAssemblyLieGroup := fun Y ↦ @RealGroupPoints.lieGroup Y
abbrev originalActionAssemblyT2Space := fun Y ↦ @RealGroupPoints.hausdorff Y
attribute [local instance] originalActionAssemblyOver originalActionAssemblyGrp
  originalActionAssemblyTopology originalActionAssemblySmooth originalActionAssemblyChartedSpace
  originalActionAssemblyLieGroup originalActionAssemblyT2Space
local instance originalActionAssemblyAlgClosure : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected (G.X.left ↘ Spec R)]
variable (P : Subobject G)
local notation "T[" Q "]" => (Q : Grp (Over (Spec R)))
local notation "𝔤" => GroupLieAlgebra (Chart G) (S ⟶ G.X)
local instance originalActionAssemblyFiniteDimensional : FiniteDimensional ℝ 𝔤 :=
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

open scoped Classical IsMulCommutative MonoidAlgebra commutatorElement in
include ϑ hϑ hθ hA hc hC in
set_option backward.isDefEq.respectTransparency false in
set_option quotPrecheck false in
set_option maxHeartbeats 2300000 in
/-- The quotient character action on the original pseudospherical types.

Blueprint: unitary_shimura.pseudospherical_weyl_invariance
-/
theorem exists_original_pseudospherical_class_action :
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
            (f : a.root → RealCoveringGroup.RealSL 2 →* (S ⟶ G.X))
            (F : a.root → (Sl2UniversalCover ⧸ sl2FourPiSubgroup) →* E)
            (hR : IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA)
              C B K M θ hs hsi a φ rot),
            let m := prescribedRootElements hR
            let metaplectic α := IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := 𝓘(ℝ, W))
              sl2DoubleCover (F α)
            (∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) ∞ (f α)) ∧
            (∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
              @Eq (Model G) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) (f α) 1 X)
                (φ α (sl2TangentLieEquiv X))) ∧
            (∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, W) ∞ (F α)) ∧
            (∀ α, C.proj.comp (F α) = (f α).comp sl2DoubleCover.proj) ∧
            ∃ (hz : ∀ α, ¬ metaplectic α → m α ∈ Subgroup.center D),
              let Z₀ := Subgroup.map p.proj (Subgroup.center D)
              let pZ := p.proj.subgroupMap (Subgroup.center D)
              let H₀ := Subgroup.closure (Set.range (fun α : {α : a.root // ¬ metaplectic α} ↦
                pZ ⟨m α.1, hz α.1 α.2⟩))
              (Subgroup.map Z₀.subtype H₀ =
                Subgroup.closure (Set.range (fun α : {α : a.root // ¬ metaplectic α} ↦
                  p.proj (m α.1)))) ∧
              let P₀ : ObjectProperty (FDRep ℂ D) :=
                fun π ↦ p.IsGenuine π.ρ ∧ IsPseudosphericalMType hR π.ρ
              QuotientCharacterActionOnClasses P₀ ((QuotientGroup.mk' H₀).comp pZ) := by
  classical
  let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
  let : IsAffine (T[P]).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : Smooth (T[P]).X.hom := hT.smooth
  let : P.arrow.hom.hom.left.IsOver (Spec R) := ⟨Over.w P.arrow.hom.hom⟩
  let : Smooth (G.X.left ↘ Spec R) := ‹Smooth G.X.hom›
  let : Smooth ((T[P]).X.left ↘ Spec R) := hT.smooth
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
  have hcentral (α : a.root) (hα : ¬ metaplectic α) :=
    prescribedRootElements_sq_eq_one_and_mem_center_of_not_metaplectic
      hR hp hi f hf hdf F hproj hF hneg hcomm α hα
  refine ⟨nA, nK, cA, cK, hLA, hLK, hcomp, a, ha, hs, hsi, φ, rot, f, F, hR,
    hf, hdf, hF, hproj, fun α hα ↦ (hcentral α hα).2, ?_, ?_⟩
  · let : IsMulCommutative M := IsMulCommutative.of_comm fun u v ↦
      Subtype.ext ((hcomm ⟨u, u.property.1⟩ ⟨v, v.property.1⟩).eq)
    exact map_closure_projected_center_elements (preimageCover C M)
      (fun α : {α : a.root // ¬ metaplectic α} ↦ ⟨m α.1, (hcentral α.1 α.2).2⟩)
  · exact pseudosphericalQuotientCharacterActionOnClasses
      hR hp hi f hf hdf F hproj hF hneg hcomm

end Langlands.RealCoveringGroups
