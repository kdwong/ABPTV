import LanglandsLean.RepresentationTheory.RealCoveringGroups.DerivedCartanInvolution
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ReductiveRootNormalization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPseudosphericalRootFamily
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealLieSimplicity

/-! # The metaplectic-root criterion for the original split Cartan -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups


local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "Model" Y:arg => (Fin (realPointsDimension (Over.left (Grp.X Y))) → ℝ)
local notation "Chart" Y:arg => 𝓘(ℝ, Model Y)

local instance originalCommutatorAssemblyOver (Y : Grp (Over (Spec R))) : Y.X.left.Over (Spec R) :=
  ⟨Y.X.hom⟩
local instance originalCommutatorAssemblyGrp (Y : Grp (Over (Spec R))) :
    GrpObj (Y.X.left.asOver (Spec R)) := Y.grp
local instance originalCommutatorAssemblyTopology (Y : Grp (Over (Spec R))) :
    TopologicalSpace (S ⟶ Y.X) :=
  realPointsTopology Y.X.left
local instance originalCommutatorAssemblySmooth (Y : Grp (Over (Spec R))) [h : Smooth Y.X.hom] :
    Smooth (Y.X.left ↘ Spec R) := h
local instance originalCommutatorAssemblyChartedSpace (Y : Grp (Over (Spec R)))
    [IsAffine Y.X.left] [Smooth Y.X.hom] :
    ChartedSpace (Model Y) (S ⟶ Y.X) := realPointsChartedSpace Y.X.left
local instance originalCommutatorAssemblyLieGroup (Y : Grp (Over (Spec R)))
    [IsAffine Y.X.left] [Smooth Y.X.hom] :
    LieGroup (Chart Y) ∞ (S ⟶ Y.X) := realPoints_lieGroup Y.X.left
local instance originalCommutatorAssemblyT2Space (Y : Grp (Over (Spec R)))
    [IsAffine Y.X.left] : T2Space (S ⟶ Y.X) :=
  realPoints_t2Space Y.X.left
local instance originalCommutatorAssemblySmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩
local instance originalCommutatorAssemblyAlgClosure : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected (G.X.left ↘ Spec R)]
variable (P : Subobject G)
local notation "T[" Q "]" => (Q : Grp (Over (Spec R)))
local notation "𝔤" => GroupLieAlgebra (Chart G) (S ⟶ G.X)
local instance originalCommutatorAssemblyFiniteDimensional : FiniteDimensional ℝ 𝔤 :=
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
set_option maxHeartbeats 2300000 in
set_option synthInstance.maxHeartbeats 80000 in
/-- The metaplectic-root criterion for the normalized homomorphisms on the original split Cartan.

Blueprint: unitary_shimura.original_cartan_rank_one_calculations
-/
theorem exists_original_metaplectic_root_criterion
    [ConnectedSpace E]
    (hG : IsGeometricallyAlmostSimple ℝ ℂ G) :
    let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
    let : IsAffine (T[P]).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth (T[P]).X.hom := hT.smooth
    let : P.arrow.hom.hom.left.IsOver (Spec R) := ⟨Over.w P.arrow.hom.hom⟩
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
          (hrad : HasCentralRadical ℝ 𝔤),
          let := ha
          ∃ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤) (rot : a.root → ℝ → Kt)
            (χ : a.root → CharacterGroup R T[P]) (c : a.root → CocharacterGroup R T[P])
            (f : a.root → RealCoveringGroup.RealSL 2 →* (S ⟶ G.X))
            (F : a.root → (Sl2UniversalCover ⧸ sl2FourPiSubgroup) →* E)
            (hR : IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA)
              C B K M θ hs hsi a φ rot),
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
            ContMDiff IK (Chart G) ∞ (C.proj.comp (Kt).subtype) ∧
            (∀ x : a, mulAutDifferential θ hs hsi (x : 𝔤) = -(x : 𝔤)) ∧
            let := hR.2.2.2.2.1
            let := (letI := hrad; isSimple_realLie_of_geometricallyAlmostSimple G hG)
            let Q := IsKilling.rootSystem a
            let form := Q.posRootForm ℤ
            (Q.IsNotG2 → ∀ α, metaplectic α ↔ ∀ β, form.rootLength β ≤ form.rootLength α) ∧
            (Q.IsG2 → ∀ α, metaplectic α) ∧
            ∃ eA : GroupLieAlgebra (Chart T[P]) (S ⟶ (T[P]).X) ≃ₗ[ℝ] a,
              (∀ v, (eA v : 𝔤) = LieGroups.homLieDifferential
                (I := Chart T[P]) (J := Chart G)
                (show (S ⟶ (T[P]).X) →* (S ⟶ G.X) from ((yonedaGrp.map P.arrow).app (op S)).hom) v) ∧
              (∀ α v, characterTangentFunctional T[P] (χ α) v = α.1 (eA v)) ∧
              (∀ α, eA (mfderiv 𝓘(ℝ, ℝ) (Chart T[P]) (cocharacterRealMap (c α))
                (1 : ℝˣ) (1 : ℝ)) = IsKilling.coroot α.1) ∧
              Subgroup.closure (Set.range (prescribedRootElements hR)) = ⊤ := by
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
  let : Group (S ⟶ (T[P]).X) := inferInstanceAs (Group (points ℝ (T[P]).X.left ℝ))
  let : GeometricallyConnected G.X.hom := ‹GeometricallyConnected (G.X.left ↘ Spec R)›
  let J : (S ⟶ (T[P]).X) →* (S ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op S)).hom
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
  refine ⟨nA, nK, cA, cK, hLA, hLK, hcomp, a, ha, hs, hsi, hrad, φ, rot, χ, c, f, F, hR,
    hχ, hχall, hcoroot, hd, hf, hdf, hF, hproj, hi, hneg, ?_⟩
  let := (letI := hrad; isSimple_realLie_of_geometricallyAlmostSimple G hG)
  have hcartan := isCartanInvolution_of_posDef_derived (mulAutDifferential θ hs hsi)
    (mfderiv_one_involutive θ hs hR.2.2.1) hpos
  have hJ : ContMDiff (Chart T[P]) (Chart G) ∞ J :=
    contMDiff_realPointsMap (T[P]).X.left P.arrow.hom.hom.left
  have hcd (α : a.root) :
      eA (mfderiv 𝓘(ℝ, ℝ) (Chart T[P]) (cocharacterRealMap (c α))
        (1 : ℝˣ) (1 : ℝ)) = IsKilling.coroot α.1 := by
    apply Subtype.ext
    rw [heA]
    have hc' : ContMDiff 𝓘(ℝ, ℝ) (Chart T[P]) ∞ (cocharacterRealMap (c α)) :=
      contMDiff_cocharacterRealMap (T[P]).X.left (c α)
    have hchain := mfderiv_comp_apply_of_eq (1 : ℝˣ) (hJ.mdifferentiableAt (by simp))
      (hc'.mdifferentiableAt (by simp)) (map_one (cocharacterRealMap (c α))) (1 : ℝ)
    change @Eq (Model G) (mfderiv 𝓘(ℝ, ℝ) (Chart G) (cocharacterRealMap (c α ≫ P.arrow))
      (1 : ℝˣ) (1 : ℝ)) _ at hchain
    exact (hchain.symm.trans (hd α)).trans
      (normalizedRootHom_H_eq_coroot a (C.proj.comp (Kt).subtype) θ hs hsi hneg
        (hR.2.2.2.2.2 α).1)
  have hcriterion := isMetaplecticRankOneMap_criterion_of_algebraic_cartan
    (θ := θ) (hθ := hs) (hθi := hsi) (IK := IK) (IA := IA) (IE := 𝓘(ℝ, W))
    G P hP.1 hT ϑ hϑ hθ hc hA
    eA heA hp hR hi hcartan hneg χ (fun α ↦ (hχ α).2) hχd c hcd f hf hdf F hproj hF
  let : ConnectedSpace Kt :=
    connectedSpace_preimage_cartanFixedSubgroup_of_compact_realForm G ϑ hϑ θ hθ hc C hp
  have hgen := prescribedRootElements_generate_of_algebraic_cartan
    G P hP.1 hT hA eA heA hR hp hi hcartan hneg χ (fun α ↦ (hχ α).2) hχd c hcd f hf hdf
  exact ⟨hcriterion.1, hcriterion.2, eA, heA, hχd, hcd, hgen⟩


end Langlands.RealCoveringGroups
