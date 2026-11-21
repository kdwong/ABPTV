import LanglandsLean.RepresentationTheory.RealCoveringGroups.DerivedCartanInvolution
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ReductiveRootNormalization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalExtension.OriginalCompatibleTorus
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitRealGroup
import LanglandsLean.RepresentationTheory.RealCoveringGroups.BorelStableSplitTorus
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelCartanIntersection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRealLieSimplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicEndpointParity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicRootHomomorphisms
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedLieStructure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCoverConnectedness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedAlgebraicRootFamily
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedRootRelations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalG2Bracket
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalRestrictionClasses
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicRootReflection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitCartanLieComparison
import LanglandsLean.AlgebraicGroups.Tori.SplitTorusSmooth
import Mathlib.Algebra.Lie.Weights.IsSimple
import Mathlib.LinearAlgebra.RootSystem.BaseExists
import Mathlib.Analysis.Matrix.Normed

/-! # The normalized family on the original algebraic split Cartan -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups


local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "Model" Y:arg => (Fin (realPointsDimension (Over.left (Grp.X Y))) → ℝ)
local notation "Chart" Y:arg => 𝓘(ℝ, Model Y)

local instance splitCartanFamilyOver (Y : Grp (Over (Spec R))) : Y.X.left.Over (Spec R) := ⟨Y.X.hom⟩
local instance splitCartanFamilyGrpObj (Y : Grp (Over (Spec R))) :
    GrpObj (Y.X.left.asOver (Spec R)) := Y.grp
local instance splitCartanFamilyTopology (Y : Grp (Over (Spec R))) : TopologicalSpace (S ⟶ Y.X) :=
  realPointsTopology Y.X.left
local instance splitCartanFamilySmooth (Y : Grp (Over (Spec R))) [h : Smooth Y.X.hom] :
    Smooth (Y.X.left ↘ Spec R) := h
local instance splitCartanFamilyCharts (Y : Grp (Over (Spec R))) [IsAffine Y.X.left] [Smooth Y.X.hom] :
    ChartedSpace (Model Y) (S ⟶ Y.X) := realPointsChartedSpace Y.X.left
local instance splitCartanFamilyLieGroup (Y : Grp (Over (Spec R))) [IsAffine Y.X.left] [Smooth Y.X.hom] :
    LieGroup (Chart Y) ∞ (S ⟶ Y.X) := realPoints_lieGroup Y.X.left
local instance splitCartanFamilyT2 (Y : Grp (Over (Spec R))) [IsAffine Y.X.left] : T2Space (S ⟶ Y.X) :=
  realPoints_t2Space Y.X.left
local instance splitCartanFamilyRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩
local instance splitCartanFamilyAlgClosure : IsAlgClosure ℝ ℂ where
  isAlgClosed := inferInstance
  isAlgebraic := inferInstance

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
variable (P : Subobject G)
local notation "T[" p "]" => (p : Grp (Over (Spec R)))
local notation "𝔤[" g "]" => GroupLieAlgebra (Chart g) (S ⟶ Grp.X g)
local instance splitCartanFamilyFinite : FiniteDimensional ℝ 𝔤[G] :=
  inferInstanceAs (FiniteDimensional ℝ (Model G))

variable [GeometricallyConnected (G.X.left ↘ Spec R)] [IsKilling ℝ 𝔤[G]]
  (hP : IsGeometricMaximalTorus ℝ ℂ G P) (hT : IsSplitTorus ℝ T[P])
  (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (S ⟶ G.X))
  (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom) (B : Subgroup (S ⟶ G.X))
  (hA : borelThetaIntersection θ B = subgroupSchemePoints G P S)
  (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
    {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E] [ConnectedSpace E]
  (C : RealCoveringGroup.AlgebraicDoubleCover (S ⟶ G.X) E)
  (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X)))

include ϑ hϑ hθ hA hc hp in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
/-- The original split algebraic Cartan supplies its normalized family and
the Lie structures of the real Cartan and its compact covering subgroup.
Every algebraic coroot occurs among the cocharacters of this family, and
the normalized endpoints generate the covering Cartan.

Blueprint: unitary_shimura.normalized_family_on_split_cartan
-/
theorem exists_normalized_family_on_splitCartan :
    let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
    let : IsAffine (T[P]).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth (T[P]).X.hom := hT.smooth
    let : Scheme.Hom.IsOver P.arrow.hom.hom.left (Spec R) := ⟨Over.w P.arrow.hom.hom⟩
    let A := borelThetaIntersection θ B
    let Kt := C.preimage (cartanFixedSubgroup θ)
    ∃ (nA nK : ℕ) (cA : ChartedSpace (Fin nA → ℝ) A) (cK : ChartedSpace (Fin nK → ℝ) Kt),
      let := cA
      let := cK
      let IA := 𝓘(ℝ, Fin nA → ℝ)
      let IK := 𝓘(ℝ, Fin nK → ℝ)
      ∃ (hLA : LieGroup IA ∞ A) (hLK : LieGroup IK ∞ Kt) (hcomp : CompactSpace Kt),
        let := hLA
        let := hLK
        let := hcomp
        ConnectedSpace Kt ∧ ContMDiff IK (Chart G) ∞ (C.proj.comp Kt.subtype) ∧
        ∃ (a : LieSubalgebra ℝ 𝔤[G]) (ha : a.IsCartanSubalgebra)
          (hs : ContMDiff (Chart G) (Chart G) ∞ θ)
          (hsi : ContMDiff (Chart G) (Chart G) ∞ θ.symm),
          let := ha
          IsCartanInvolution (mulAutDifferential θ hs hsi) ∧
          (∀ x : a, mulAutDifferential θ hs hsi (x : 𝔤[G]) = -(x : 𝔤[G])) ∧
          ∃ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤[G]) (rot : a.root → ℝ → Kt)
            (f : a.root → RealCoveringGroup.RealSL 2 →* (S ⟶ G.X)) (c : a.root → CocharacterGroup R T[P])
            (hR : IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA) C B
              (cartanFixedSubgroup θ) (compactCartanIntersection θ B) θ hs hsi a φ rot),
            (∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) ∞ (f α)) ∧
            (∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
              @Eq (Model G) (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) (f α) 1 X)
                (φ α (sl2TangentLieEquiv X))) ∧
            (∀ α, @Eq (Model G) (mfderiv 𝓘(ℝ, ℝ) (Chart G) (cocharacterRealMap (c α ≫ P.arrow))
              (1 : ℝˣ) (1 : ℝ)) (φ α sl2H)) ∧
            Subgroup.closure (Set.range (prescribedRootElements hR)) = ⊤ ∧
            (∀ (χ : CharacterGroup R T[P]) (d : CocharacterGroup R T[P]), χ ≠ (0 : T[P] ⟶ 𝔾ₘ R) →
              (∃ X : 𝔤[G], X ≠ 0 ∧ IsAlgebraicAdjointWeight G.X.left (T[P]).X.left P.arrow.hom.hom.left χ X) →
              IsAlgebraicCoroot P.arrow χ d → d ∈ Set.range c) ∧
            ∃ (e : 𝔤[T[P]] ≃ₗ[ℝ] a) (χ : a.root → CharacterGroup R T[P]),
              (let J : (S ⟶ (T[P]).X) →* (S ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op S)).hom
               ∀ v, (e v : 𝔤[G]) = LieGroups.homLieDifferential
                 (I := Chart T[P]) (J := Chart G) J v) ∧
              (∀ α, IsAlgebraicAdjointWeight G.X.left (T[P]).X.left
                P.arrow.hom.hom.left (χ α) (φ α sl2E)) ∧
              (∀ α, χ α ≠ (0 : T[P] ⟶ 𝔾ₘ R)) ∧
              (∀ α v, characterTangentFunctional T[P] (χ α) v = α.1 (e v)) ∧
              ∀ α, e (mfderiv 𝓘(ℝ, ℝ) (Chart T[P]) (cocharacterRealMap (c α))
                (1 : ℝˣ) (1 : ℝ)) = IsKilling.coroot α.1 := by
  classical
  let : Smooth (G.X.left ↘ Spec R) := ‹Smooth G.X.hom›
  let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
  let : IsAffine (T[P]).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : Smooth (T[P]).X.hom := hT.smooth
  let : Scheme.Hom.IsOver P.arrow.hom.hom.left (Spec R) := ⟨Over.w P.arrow.hom.hom⟩
  let A := borelThetaIntersection θ B
  let K := cartanFixedSubgroup θ
  let Kt := C.preimage K
  let : CompactSpace K :=
    cartanFixedSubgroup_compactSpace_of_compact_realForm G.X.left ϑ.hom.hom θ hθ hc
  let hcomp : CompactSpace Kt := preimage_compactSpace C K hp
  let := hcomp
  have hconn : ConnectedSpace Kt :=
    connectedSpace_preimage_cartanFixedSubgroup_of_compact_realForm G ϑ hϑ θ hθ hc C hp
  obtain ⟨nK, cK, hLK, hk, _⟩ := exists_lieGroup_cartanFixedSubgroup G ϑ hϑ θ hθ
  let := cK
  let := hLK
  let VK := Fin nK → ℝ
  let cKt := coverPreimageChartedSpace (V := VK) C K hp
  let := cKt
  let hLKt := coverPreimage_lieGroup (V := VK) C K hp
  let := hLKt
  let IK := 𝓘(ℝ, VK)
  have hi : ContMDiff IK (Chart G) ∞ (C.proj.comp Kt.subtype) :=
    hk.comp (coverPreimage_proj_isLocalDiffeomorph (V := VK) C K hp).contMDiff
  obtain ⟨nA, cA, hLA, hj, _, hinj, eG, eA, dθ, heG, heA, hdθ, _, hpos, hrad, hneg,
    hCartan, htri, hroots, hweight, _⟩ :=
      exists_splitCartan_lie_comparison (W := Model G) G P hP hT ϑ hϑ θ hθ B hA hc
  let := cA
  let := hLA
  let := hrad
  let IA := 𝓘(ℝ, Fin nA → ℝ)
  let a := (LieGroups.homLieHom A.subtype hj).range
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
  have hcartan : IsCartanInvolution (mulAutDifferential θ hs hsi) := by
    apply isCartanInvolution_of_posDef_derived
    · exact mfderiv_one_involutive θ hs hinv
    · rw [hθder]
      exact hpos
  have hneg' (x : a) : mulAutDifferential θ hs hsi (x : 𝔤[G]) = -(x : 𝔤[G]) := by
    rw [hθder]
    exact hneg x
  let : IsAlgebraicGroup G.X.left (Spec R) := {
    toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := inferInstance }
    toLocallyOfFiniteType := inferInstance }
  let : TopologicalSpace (points ℝ G.X.left ℝ) := realPointsTopology G.X.left
  let : ChartedSpace (Model G) (points ℝ G.X.left ℝ) := realPointsChartedSpace G.X.left
  let : LieGroup (Chart G) ∞ (points ℝ G.X.left ℝ) := realPoints_lieGroup G.X.left
  let θ₀ : MulAut (points ℝ G.X.left ℝ) := θ
  let B₀ : Subgroup (points ℝ G.X.left ℝ) := B
  let C₀ : RealCoveringGroup.AlgebraicDoubleCover (points ℝ G.X.left ℝ) E := C
  let : ChartedSpace (Fin nA → ℝ) (borelThetaIntersection θ₀ B₀) := cA
  let : LieGroup IA ∞ (borelThetaIntersection θ₀ B₀) := hLA
  let : ChartedSpace VK (C₀.preimage (cartanFixedSubgroup θ₀)) := cKt
  let : LieGroup IK ∞ (C₀.preimage (cartanFixedSubgroup θ₀)) := hLKt
  let : CompactSpace (C₀.preimage (cartanFixedSubgroup θ₀)) := hcomp
  obtain ⟨φ, rot, f, c, hR, hf, hdf, hd, hH⟩ :=
    exists_normalized_rootFamily_of_algebraicCartan (IG := Chart G) (IA := IA) (IK := IK)
      G.X.left θ₀ B₀ C₀ hinv hcartan hneg'
      hp hi hLie P hP.1 hA
  let : IsMonHom (P.arrow.hom.hom.left.asOver (Spec R)) := inferInstanceAs (IsMonHom P.arrow.hom.hom)
  let : Smooth ((T[P]).X.left ↘ Spec R) := hT.smooth
  let : TopologicalSpace (points ℝ (T[P]).X.left ℝ) := realPointsTopology (T[P]).X.left
  let : ChartedSpace (Model T[P]) (points ℝ (T[P]).X.left ℝ) := realPointsChartedSpace (T[P]).X.left
  let : LieGroup (Chart T[P]) ∞ (points ℝ (T[P]).X.left ℝ) := realPoints_lieGroup (T[P]).X.left
  let J : (S ⟶ (T[P]).X) →* (S ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op S)).hom
  have hJ : ContMDiff (Chart T[P]) (Chart G) ∞ J :=
    contMDiff_realPointsMap (T[P]).X.left P.arrow.hom.hom.left
  have hχ_exists (α : a.root) :
      ∃ χ : CharacterGroup R T[P],
        χ ≠ (0 : T[P] ⟶ 𝔾ₘ R) ∧
        (fun x : a ↦ mvfderiv (Chart T[P]) (fun t ↦ (characterRealUnit χ t : ℝ)) 1
          (eA.symm x)) = (α.1 : a → ℝ) := by
    obtain ⟨χ, hχne, hχ⟩ := hroots.surjOn
      ⟨show (α.1 : a → ℝ) ≠ 0 from a.isNonZero_coe_root α, α.1.genWeightSpace_ne_bot⟩
    exact ⟨χ, hχne.1, hχ⟩
  choose χ hχne hχd using hχ_exists
  have hG_id (x : 𝔤[G]) : eG x = x := by
    rw [heG, mfderiv_id]
    rfl
  have hG_symm (x : 𝔤[G]) : eG.symm x = x :=
    (hG_id (eG.symm x)).symm.trans (eG.apply_symm_apply x)
  have hχ (α : a.root) :
      IsAlgebraicAdjointWeight G.X.left (T[P]).X.left P.arrow.hom.hom.left (χ α) (φ α sl2E) := by
    have hw : φ α sl2E ∈ rootSpace a (α.1 : a → ℝ) :=
      weightSpace_le_genWeightSpace 𝔤[G] _ (hR.2.2.2.2.2 α).1.2.2.2.1
    have h := (hweight (χ α) (φ α sl2E)).mp (by
      change φ α sl2E ∈ rootSpace a (fun x : a ↦ mvfderiv (Chart T[P])
        (fun t ↦ (characterRealUnit (χ α) t : ℝ)) 1 (eA.symm x))
      rw [hχd α]
      exact hw)
    exact (hG_symm (φ α sl2E)) ▸ h
  have hχd' (α : a.root) (v : 𝔤[T[P]]) :
      characterTangentFunctional T[P] (χ α) v = α.1 (eA v) := by
    change @Eq ℝ (mvfderiv (Chart T[P])
      (fun t : (S ⟶ (T[P]).X) ↦ (characterRealUnit (χ α) t : ℝ)) 1 v) (α.1 (eA v))
    have h := congrFun (hχd α) (eA v)
    simpa only [eA.symm_apply_apply] using h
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
    exact hchain.symm.trans (hd α)
  have hgen : Subgroup.closure (Set.range (prescribedRootElements hR)) = ⊤ :=
    prescribedRootElements_generate_of_algebraic_cartan G P hP.1 hT hA eA.toLinearEquiv
      heA hR hp hi hcartan hneg' χ hχ hχd' c hcd f hf hdf
  refine ⟨nA, nK, cA, cKt, hLA, hLKt, hcomp, hconn, hi, a, hCartan, hs, hsi, hcartan, hneg',
    φ, rot, f, c, hR, hf, hdf, fun α ↦ (hd α).trans (hH α).symm, hgen, ?_,
      ⟨eA.toLinearEquiv, χ, heA, hχ, hχne, hχd', hcd⟩⟩
  intro χ d hχ hw hcoroot
  let ψ (x : a) : ℝ := mvfderiv (Chart T[P]) (fun t ↦ (characterRealUnit χ t : ℝ)) 1 (eA.symm x)
  have hψ : ψ ≠ 0 ∧ rootSpace a ψ ≠ ⊥ := hroots.mapsTo ⟨hχ, hw⟩
  let wt : Weight ℝ a 𝔤[G] := ⟨ψ, hψ.2⟩
  have hwt : wt.IsNonZero := hψ.1
  let α : a.root := ⟨wt, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt⟩⟩
  obtain ⟨F, hF, hFH, hFE, hFθ⟩ :=
    exists_normalized_algebraicRootHom G P hP hT ϑ hϑ θ hθ B hA hc χ ⟨hχ, hw⟩ d hcoroot
  have he : F sl2E ∈ weightSpace 𝔤[G] (α.1 : a → ℝ) := by
    apply (mem_weightSpace _ _).mpr
    intro x
    have hx := hFE (eA.symm x)
    rw [← heA, eA.apply_symm_apply] at hx
    exact hx
  have hτ (X : SpecialLinear.sl (Fin 2) ℝ) :
      F (sl2NegativeTranspose X) = mulAutDifferential θ hs hsi (F X) := hFθ X
  have hdiag := (hFH.symm.trans (cartan_root_hom_H_eq_coroot a
    (mulAutDifferential θ hs hsi) hneg' α F hF he hτ)).trans (hd α).symm
  refine ⟨α, (cancel_mono P.arrow).mp ?_⟩
  let : IsAffine G.X.left := inferInstance
  apply cocharacter_ext_of_mfderiv_apply_eq (I := Chart G)
    (contMDiff_cocharacterRealMap (I := Chart G) G.X.left (c α ≫ P.arrow))
    (contMDiff_cocharacterRealMap (I := Chart G) G.X.left (d ≫ P.arrow))
  exact hdiag.symm

include hP hT ϑ hϑ hθ hA hc hp in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
/-- Every continuous group automorphism of the original real group lifts
uniquely to its given connected double cover. The common monodromy of the
normalized full rotations is determined by the root lengths. -/
theorem existsUnique_lift_on_splitCartan
    [LieAlgebra.IsSimple ℝ 𝔤[G]] (f₀ : (S ⟶ G.X) ≃ₜ* (S ⟶ G.X)) :
    ∃! α : E ≃ₜ* E, ∀ x, C.proj (α x) = f₀ (C.proj x) := by
  classical
  let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
  let : IsAffine (T[P]).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : Smooth (T[P]).X.hom := hT.smooth
  let : Scheme.Hom.IsOver P.arrow.hom.hom.left (Spec R) := ⟨Over.w P.arrow.hom.hom⟩
  let : GeometricallyConnected G.X.hom := ‹GeometricallyConnected (G.X.left ↘ Spec R)›
  obtain ⟨nA, nK, cA, cK, hLA, hLK, hcomp, _, _, a, ha, hs, hsi, hcartan, hneg,
    φ, r, f, c, hR, hf, hdf, _, _, _, e, χ, he, hχ, _, hχd, hcd⟩ :=
    exists_normalized_family_on_splitCartan G P hP hT ϑ hϑ θ hθ B hA hc C hp
  let := cA
  let := cK
  let := hLA
  let := hLK
  let := hcomp
  let := ha
  let := hR.2.2.2.2.1
  exact existsUnique_cover_lift_of_algebraic_cartan G P hP.1 hT ϑ hϑ hθ hc hA
    e he hp hR hcartan hneg χ hχ hχd c hcd f hf hdf f₀

include hP hT ϑ hϑ hθ hA hc hp in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
open scoped Matrix.Norms.Operator in
/-- The original split torus supplies a Cartan and a normalized rank-one
family whose full-rotation monodromy is determined in every connected
double cover.

Blueprint: unitary_shimura.normalized_family_on_split_cartan
-/
theorem exists_rankOneRotation_monodromy_family_on_splitCartan
    [LieAlgebra.IsSimple ℝ 𝔤[G]] :
    let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
    let : IsAffine (T[P]).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
    let : Smooth (T[P]).X.hom := hT.smooth
    ∃ (a : LieSubalgebra ℝ 𝔤[G]) (ha : a.IsCartanSubalgebra)
      (htri : IsTriangularizable ℝ a 𝔤[G]),
      let := ha
      let := htri
      let J : (S ⟶ (T[P]).X) →* (S ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op S)).hom
      (LieGroups.homLieDifferential (I := Chart T[P]) (J := Chart G) J).toLinearMap.range =
        a.toSubmodule ∧
      ∃ (dθ : 𝔤[G] ≃ₗ⁅ℝ⁆ 𝔤[G])
        (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤[G])
        (f : a.root → RealCoveringGroup.RealSL 2 →* (S ⟶ G.X))
        (hf : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (Chart G) ∞ (f i))
        (r : a.root → ℝ → E)
        (m : a.root → C.preimage (compactCartanIntersection θ B)),
        IsCartanInvolution dθ ∧
        (∀ x : a, dθ (x : 𝔤[G]) = -(x : 𝔤[G])) ∧
        (∀ i, φ i ≠ 0) ∧
        (∀ i, φ i sl2E ∈ weightSpace 𝔤[G] (i.1 : a → ℝ)) ∧
        (∀ i, φ i sl2F ∈ rootSpace a (-i.1 : Weight ℝ a 𝔤[G])) ∧
        (∀ i X, φ i (sl2NegativeTranspose X) = dθ (φ i X)) ∧
        (∀ i (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
          LieGroups.homLieDifferential (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (J := Chart G) (f i) X =
            φ i (sl2TangentLieEquiv X)) ∧
        let Q := IsKilling.rootSystem a
        let form := Q.posRootForm ℤ
        Finite (compactCartanIntersection θ B) ∧
        Subgroup.closure (Set.range m) = ⊤ ∧
        (∀ i, (m i : E) = r i Real.pi) ∧
        (∀ i, Continuous (r i)) ∧
        (∀ i, r i 0 = 1) ∧
        (∀ i t, r i (-t) = (r i t)⁻¹) ∧
        (∀ i t, C.proj (r i t) = f i (sl2Rotation t)) ∧
        (∀ i k, ∃ u : ℝ, (u = 1 ∨ u = -1) ∧ ∀ t : ℝ,
          r k (Real.pi / 2) * r i t * (r k (Real.pi / 2))⁻¹ =
            r (Q.reflectionPerm k i) (u * t)) ∧
        (∀ {F : Type*} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
          [T2Space F] [ConnectedSpace F]
          (D : RealCoveringGroup.AlgebraicDoubleCover (S ⟶ G.X) F)
          (hD : IsCoveringMap (D.proj : F → (S ⟶ G.X))),
          (∃ i, Q.IsG2 ∨ ∀ j, form.rootLength j ≤ form.rootLength i) ∧ (∀ i,
            let loop := rankOneRotationLoop (f i) (hf i).continuous
            hD.liftPath loop 1 (loop.source.trans D.proj.map_one.symm) 1 = 1 ↔
              ¬ (Q.IsG2 ∨ ∀ j, form.rootLength j ≤ form.rootLength i))) := by
  classical
  let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
  let : IsAffine (T[P]).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : Smooth (T[P]).X.hom := hT.smooth
  let : Scheme.Hom.IsOver P.arrow.hom.hom.left (Spec R) := ⟨Over.w P.arrow.hom.hom⟩
  let : GeometricallyConnected G.X.hom := ‹GeometricallyConnected (G.X.left ↘ Spec R)›
  obtain ⟨nA, nK, cA, cK, hLA, hLK, hcomp, _, hi, a, ha, hs, hsi, hcartan, hneg,
    φ, r, f, c, hR, hf, hdf, _, hgen, _, e, χ, he, hχ, _, hχd, hcd⟩ :=
    exists_normalized_family_on_splitCartan G P hP hT ϑ hϑ θ hθ B hA hc C hp
  let := cA
  let := cK
  let := hLA
  let := hLK
  let := hcomp
  let := ha
  let htri := hR.2.2.2.2.1
  let := htri
  let dθ := mulAutDifferential θ hs hsi
  have hnonzero (i : a.root) : φ i ≠ 0 := (hR.2.2.2.2.2 i).1.2.1
  have hupper (i : a.root) : φ i sl2E ∈ weightSpace 𝔤[G] (i.1 : a → ℝ) :=
    (hR.2.2.2.2.2 i).1.2.2.2.1
  have hθφ (i : a.root) X : φ i (sl2NegativeTranspose X) = dθ (φ i X) :=
    (hR.2.2.2.2.2 i).1.2.2.2.2.2 X
  have hlower (i : a.root) : φ i sl2F ∈ rootSpace a (-i.1 : Weight ℝ a 𝔤[G]) :=
    mem_rootSpace_sl2F_of_involution a dθ hneg _ (φ i) (hupper i) (hθφ i)
  let r₀ (i : a.root) (t : ℝ) : E := (r i t : E)
  let m := prescribedRootElements hR
  let : CompactSpace (cartanFixedSubgroup θ) :=
    cartanFixedSubgroup_compactSpace_of_compact_realForm G.X.left ϑ.hom.hom θ hθ hc
  have hfin := (compactCartanIntersection_finite_and_sq_eq_one G P hP.1 hT θ B hA).1
  have hrot (i : a.root) := (hR.2.2.2.2.2 i).2.1
  refine ⟨a, ha, htri, ?_, dθ, φ, f, hf, r₀, m, hcartan, hneg, hnonzero, hupper, hlower,
    hθφ, hdf, hfin, hgen, fun _ ↦ rfl, fun i ↦ continuous_subtype_val.comp (hrot i).1.continuous,
    fun i ↦ congrArg Subtype.val (hrot i).2.1, fun i t ↦ congrArg Subtype.val ((hrot i).map_neg t),
    fun i t ↦ congrFun ((hrot i).project_eq_map_sl2Rotation hi (f i) (hf i) (hdf i)) t, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨v, rfl⟩
      exact (he v) ▸ (e v).property
    · intro hx
      refine ⟨e.symm ⟨x, hx⟩, ?_⟩
      exact (he (e.symm ⟨x, hx⟩)).symm.trans
        (congrArg (fun y : a ↦ (y : 𝔤[G])) (e.apply_symm_apply ⟨x, hx⟩))
  · let : IsAlgebraicGroup G.X.left (Spec R) := {
      toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := inferInstance }
      toLocallyOfFiniteType := inferInstance }
    obtain ⟨d, inclusion, hinclusion⟩ := exists_closedImmersion_generalLinear (k := ℝ) G.X.left
    let : IsClosedImmersion inclusion.hom.hom.left := hinclusion
    let A := Matrix (Fin d) (Fin d) ℝ
    let : CompleteSpace A := FiniteDimensional.complete ℝ A
    let ρ : (S ⟶ G.X) →* Aˣ := generalLinearRealPointHom G.X.left d inclusion
    have hρ : ContMDiff (Chart G) 𝓘(ℝ, A) ∞ ρ := TauCeti.Lie.contMDiff_of_continuous_monoidHom ρ
      (continuous_generalLinearRealPointHom G.X.left d inclusion)
    intro i k
    obtain ⟨ε, hε⟩ := normalizedQuarterRotation_conj_eq_or_reverse hR f hf hdf hp hneg ρ hρ
      (injective_generalLinearRealPointHom G.X.left d inclusion) i k
    cases ε
    · refine ⟨-1, Or.inr rfl, fun t ↦ ?_⟩
      rw [neg_one_mul]
      exact congrArg (fun x : C.preimage (cartanFixedSubgroup θ) ↦ (x : E)) (hε t)
    · refine ⟨1, Or.inl rfl, fun t ↦ ?_⟩
      rw [one_mul]
      exact congrArg (fun x : C.preimage (cartanFixedSubgroup θ) ↦ (x : E)) (hε t)
  · dsimp only
    intro F _ _ _ _ _ D hD
    exact rankOneRotation_monodromy_of_algebraic_cartan G P hP.1 hT ϑ hϑ hθ hc hA
      e he hp hR hcartan hneg χ hχ hχd c hcd f hf hdf D hD

section Extension

open scoped Matrix.Norms.Operator

private abbrev isSmoothHalfLevelExtension
    {q : ℕ} {K' M' κ V : Type*} [Group K'] [TopologicalSpace K']
    [ChartedSpace (Fin q → ℝ) K'] [Group M'] [AddCommGroup V] [Module ℂ V]
    [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (hV : Module.Finite ℂ V) (j : M' →* K')
    (Z : κ → GroupLieAlgebra 𝓘(ℝ, Fin q → ℝ) K')
    (δ : Representation ℂ M' V) (σ : Representation ℂ K' V) : Prop :=
  ∃ hσ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, Fin q → ℝ)) hV σ,
    σ.comp j = δ ∧ Representation.IsIrreducible σ ∧
      HasRepresentationLevelAtMost (I := 𝓘(ℝ, Fin q → ℝ)) hV σ hσ Z (1 / 2)

variable [LieAlgebra.IsSimple ℝ 𝔤[G]]

include hP hT ϑ hϑ hθ hA hc hp in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
/-- Each pseudospherical Cartan type for the constructed normalized family
extends uniquely. Restriction is a bijection on isomorphism classes.

Blueprint: unitary_shimura.pseudospherical_extension_on_split_cartan
-/
theorem exists_pseudospherical_extension_on_splitCartan :
    let A := borelThetaIntersection θ B
    let Kt := C.preimage (cartanFixedSubgroup θ)
    let Mt := C.preimage (compactCartanIntersection θ B)
    ∃ (nA nK : ℕ) (cA : ChartedSpace (Fin nA → ℝ) A) (cK : ChartedSpace (Fin nK → ℝ) Kt),
      let := cA
      let := cK
      let IA := 𝓘(ℝ, Fin nA → ℝ)
      let IK := 𝓘(ℝ, Fin nK → ℝ)
      ∃ (hLA : LieGroup IA ∞ A) (hLK : LieGroup IK ∞ Kt) (hcomp : CompactSpace Kt),
        let := hLA
        let := hLK
        let := hcomp
        ∃ (a : LieSubalgebra ℝ 𝔤[G]) (ha : a.IsCartanSubalgebra)
          (hs : ContMDiff (Chart G) (Chart G) ∞ θ)
          (hsi : ContMDiff (Chart G) (Chart G) ∞ θ.symm),
          let := ha
          ∃ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤[G]) (rot : a.root → ℝ → Kt)
            (hR : IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA)
              C B (cartanFixedSubgroup θ) (compactCartanIntersection θ B) θ hs hsi a φ rot),
            (∀ (V : Type u) [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
              (hV : Module.Finite ℂ V) (δ : Representation ℂ Mt V),
              IsPseudosphericalMType hR δ → ∃! σ : Representation ℂ Kt V,
                isSmoothHalfLevelExtension (q := nK) hV (coveredCartanInclusion hR)
                  (compactRootVectors hR) δ σ) ∧
            ∃ q : {τ : CompactType (I := IK) (K := Kt) // IsPseudosphericalCompactType hR τ} ≃
                Quotient (isIsomorphicSetoid (pseudosphericalCartanRepresentations hR).FullSubcategory),
              ∀ τ : (pseudosphericalCompactRepresentations hR).FullSubcategory,
                let res := Action.res (FGModuleCat ℂ) (coveredCartanInclusion hR)
                ∃ hres : pseudosphericalCartanRepresentations hR (res.obj τ.obj),
                  q ⟨compactTypeMk τ.obj τ.property.choose τ.property.choose_spec.1,
                    (hasCompactTypeLevelAtMost_mk (compactRootVectors hR) (1 / 2)
                      τ.obj τ.property.choose τ.property.choose_spec.1).mpr τ.property.choose_spec.2⟩ =
                    Quotient.mk _ ⟨res.obj τ.obj, hres⟩ := by
  classical
  let A := borelThetaIntersection θ B
  let Kt := C.preimage (cartanFixedSubgroup θ)
  let : Smooth (G.X.left ↘ Spec R) := ‹Smooth G.X.hom›
  let : IsClosedImmersion P.arrow.hom.hom.left := hP.1
  let : IsAffine (T[P]).X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : Smooth (T[P]).X.hom := hT.smooth
  let : Scheme.Hom.IsOver P.arrow.hom.hom.left (Spec R) := ⟨Over.w P.arrow.hom.hom⟩
  obtain ⟨nA, nK, cA, cK, hLA, hLK, hcomp, hconn, hi, a, hCartan, hs, hsi, hcartan, hneg,
    φ, rot, f, _, hR, hf, hdf, _, hM, _⟩ :=
      exists_normalized_family_on_splitCartan G P hP hT ϑ hϑ θ hθ B hA hc C hp
  let := cA
  let := cK
  let := hLA
  let := hLK
  let := hcomp
  let := hconn
  let := hCartan
  let := hR.2.2.2.2.1
  let IA := 𝓘(ℝ, Fin nA → ℝ)
  let IK := 𝓘(ℝ, Fin nK → ℝ)
  let : IsAlgebraicGroup G.X.left (Spec R) := {
    toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := inferInstance }
    toLocallyOfFiniteType := inferInstance }
  let : TopologicalSpace (points ℝ G.X.left ℝ) := realPointsTopology G.X.left
  let : ChartedSpace (Model G) (points ℝ G.X.left ℝ) := realPointsChartedSpace G.X.left
  let : LieGroup (Chart G) ∞ (points ℝ G.X.left ℝ) := realPoints_lieGroup G.X.left
  let θ₀ : MulAut (points ℝ G.X.left ℝ) := θ
  let B₀ : Subgroup (points ℝ G.X.left ℝ) := B
  let C₀ : RealCoveringGroup.AlgebraicDoubleCover (points ℝ G.X.left ℝ) E := C
  let : ChartedSpace (Fin nA → ℝ) (borelThetaIntersection θ₀ B₀) := cA
  let : LieGroup IA ∞ (borelThetaIntersection θ₀ B₀) := hLA
  let : ChartedSpace (Fin nK → ℝ) (C₀.preimage (cartanFixedSubgroup θ₀)) := cK
  let : LieGroup IK ∞ (C₀.preimage (cartanFixedSubgroup θ₀)) := hLK
  let : CompactSpace (C₀.preimage (cartanFixedSubgroup θ₀)) := hcomp
  let : ConnectedSpace (C₀.preimage (cartanFixedSubgroup θ₀)) := hconn
  have hcomm (x y : A) : Commute (x : S ⟶ G.X) (y : S ⟶ G.X) := by
    let j : (S ⟶ (T[P]).X) →* (S ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op S)).hom
    have hrange : A = j.range := hA
    have hmem (t : A) : (t : S ⟶ G.X) ∈ j.range := by
      rw [← hrange]
      exact t.property
    obtain ⟨p, hp⟩ := hmem x
    obtain ⟨q, hq⟩ := hmem y
    rw [← hp, ← hq]
    exact (show Commute p q from Langlands.Tori.realPoints_mul_comm _ hT p q).map j
  obtain ⟨r, j, hj⟩ := exists_closedImmersion_generalLinear (k := ℝ) G.X.left
  let : IsClosedImmersion j.hom.hom.left := hj
  let M := Matrix (Fin r) (Fin r) ℝ
  let : CompleteSpace M := FiniteDimensional.complete ℝ M
  let ρ : (S ⟶ G.X) →* Mˣ := generalLinearRealPointHom G.X.left r j
  have hρ : ContMDiff (Chart G) 𝓘(ℝ, M) ∞ ρ := TauCeti.Lie.contMDiff_of_continuous_monoidHom ρ
    (continuous_generalLinearRealPointHom G.X.left r j)
  have hρi : Function.Injective ρ := injective_generalLinearRealPointHom G.X.left r j
  let base := Classical.choice (RootPairing.nonempty_base (IsKilling.rootSystem a))
  refine ⟨nA, nK, cA, cK, hLA, hLK, hcomp, a, hCartan, hs, hsi, φ, rot, hR, ?_, ?_⟩
  · intro V _ _ _ _ hV δ hps
    let := hV
    exact existsUnique_pseudospherical_compact_extension_of_irreducible_cartan hR hp hi hneg ρ hρ
      hρi base f hf hdf hcomm δ hps hcartan hV (Module.finBasis ℂ V).equivFun hM
  · have hperiod (α : a.root) : rot α (4 * Real.pi) = 1 :=
      IsNormalizedRootRotation.four_pi_of_integrates C hp (cartanFixedSubgroup θ)
        (hR.2.2.2.2.2 α).2.1 hi (f α) (hf α) (hdf α)
    let : HasCentralRadical ℝ 𝔤[G] :=
      hasCentralRadical_of_radical_le ℝ _ (by rw [radical_eq_bot]; exact bot_le)
    refine ⟨pseudosphericalRestrictionEquiv hR hp hi hneg hperiod ?_, ?_⟩
    · intro π hps
      let := Module.restrictScalars ℝ ℂ π
      let := IsScalarTower.restrictScalars ℝ ℂ π
      obtain ⟨σ, ⟨hσ, hres, hirr, hlev⟩, _⟩ :=
        existsUnique_pseudospherical_compact_extension_of_irreducible_cartan hR hp hi hneg ρ hρ
          hρi base f hf hdf hcomm π.ρ hps hcartan (inferInstance : Module.Finite ℂ π)
          (Module.finBasis ℂ π).equivFun hM
      exact ⟨σ, hσ, hres, hirr, hlev⟩
    · intro τ
      exact pseudosphericalRestrictionEquiv_apply_compactTypeMk hR hp hi hneg hperiod _ τ

omit [IsKilling ℝ 𝔤[G]] [LieAlgebra.IsSimple ℝ 𝔤[G]] in
include hP hT ϑ hϑ hθ hA hc hp in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
/-- Geometric almost-simplicity and the original compact real form supply
real Lie simplicity, so every pseudospherical Cartan type extends uniquely
and restriction gives the specified bijection on isomorphism classes.
The original Borel-intersection comparison remains explicit.

Blueprint: unitary_shimura.pseudospherical_extension_on_split_cartan
-/
theorem exists_pseudospherical_extension_of_geometricallyAlmostSimple
    (hG : IsGeometricallyAlmostSimple ℝ ℂ G) :
    let A := borelThetaIntersection θ B
    let Kt := C.preimage (cartanFixedSubgroup θ)
    let Mt := C.preimage (compactCartanIntersection θ B)
    ∃ (nA nK : ℕ) (cA : ChartedSpace (Fin nA → ℝ) A) (cK : ChartedSpace (Fin nK → ℝ) Kt),
      let := cA
      let := cK
      let IA := 𝓘(ℝ, Fin nA → ℝ)
      let IK := 𝓘(ℝ, Fin nK → ℝ)
      ∃ (hLA : LieGroup IA ∞ A) (hLK : LieGroup IK ∞ Kt) (hcomp : CompactSpace Kt),
        let := hLA
        let := hLK
        let := hcomp
        ∃ (a : LieSubalgebra ℝ 𝔤[G]) (ha : a.IsCartanSubalgebra)
          (hs : ContMDiff (Chart G) (Chart G) ∞ θ)
          (hsi : ContMDiff (Chart G) (Chart G) ∞ θ.symm),
          let := ha
          ∃ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤[G]) (rot : a.root → ℝ → Kt)
            (hR : IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA)
              C B (cartanFixedSubgroup θ) (compactCartanIntersection θ B) θ hs hsi a φ rot),
            (∀ (V : Type u) [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
              (hV : Module.Finite ℂ V) (δ : Representation ℂ Mt V),
              IsPseudosphericalMType hR δ → ∃! σ : Representation ℂ Kt V,
                isSmoothHalfLevelExtension (q := nK) hV (coveredCartanInclusion hR)
                  (compactRootVectors hR) δ σ) ∧
            ∃ q : {τ : CompactType (I := IK) (K := Kt) // IsPseudosphericalCompactType hR τ} ≃
                Quotient (isIsomorphicSetoid (pseudosphericalCartanRepresentations hR).FullSubcategory),
              ∀ τ : (pseudosphericalCompactRepresentations hR).FullSubcategory,
                let res := Action.res (FGModuleCat ℂ) (coveredCartanInclusion hR)
                ∃ hres : pseudosphericalCartanRepresentations hR (res.obj τ.obj),
                  q ⟨compactTypeMk τ.obj τ.property.choose τ.property.choose_spec.1,
                    (hasCompactTypeLevelAtMost_mk (compactRootVectors hR) (1 / 2)
                      τ.obj τ.property.choose τ.property.choose_spec.1).mpr τ.property.choose_spec.2⟩ =
                    Quotient.mk _ ⟨res.obj τ.obj, hres⟩ := by
  let := isSimple_realLie_of_geometricallyAlmostSimple_of_compactRealForm G hG ϑ hϑ θ hθ hc
  exact exists_pseudospherical_extension_on_splitCartan G P hP hT ϑ hϑ θ hθ B hA hc C hp

section OriginalProposition

omit [IsKilling ℝ 𝔤[G]] [LieAlgebra.IsSimple ℝ 𝔤[G]] in
local instance originalExtensionSmooth : Smooth (G.X.left ↘ Spec R) := ‹Smooth G.X.hom›
omit [IsKilling ℝ 𝔤[G]] [LieAlgebra.IsSimple ℝ 𝔤[G]] in
local instance originalExtensionAlgebraicGroup : IsAlgebraicGroup G.X.left (Spec R) := {
  toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := inferInstance }
  toLocallyOfFiniteType := inferInstance }

omit [IsKilling ℝ 𝔤[G]] [LieAlgebra.IsSimple ℝ 𝔤[G]] in
include ϑ hϑ hθ hc hp in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4500000 in
/-- Proposition 5.2 of ABPTV. The given group, geometric Borel,
Cartan involution, compact real form and connected cover are retained.
The original Borel/Cartan comparison is constructed inside the proof rather
than added as a hypothesis. The compatible split maximal torus is constructed from the given algebraic Borel and involution.

Blueprint: unitary_shimura.pseudospherical_extension
-/
theorem exists_original_pseudospherical_compact_extension
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (B₀ : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B₀) :
    let Q := subgroupSchemePoints G B₀ S
    let A := borelThetaIntersection θ Q
    let Kt := C.preimage (cartanFixedSubgroup θ)
    let Mt := C.preimage (compactCartanIntersection θ Q)
    ∃ (nA nK : ℕ) (cA : ChartedSpace (Fin nA → ℝ) A) (cK : ChartedSpace (Fin nK → ℝ) Kt),
      let := cA
      let := cK
      let IA := 𝓘(ℝ, Fin nA → ℝ)
      let IK := 𝓘(ℝ, Fin nK → ℝ)
      ∃ (hLA : LieGroup IA ∞ A) (hLK : LieGroup IK ∞ Kt) (hcomp : CompactSpace Kt),
        let := hLA
        let := hLK
        let := hcomp
        ∃ (a : LieSubalgebra ℝ 𝔤[G]) (ha : a.IsCartanSubalgebra)
          (hs : ContMDiff (Chart G) (Chart G) ∞ θ)
          (hsi : ContMDiff (Chart G) (Chart G) ∞ θ.symm),
          let := ha
          ∃ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤[G]) (rot : a.root → ℝ → Kt)
            (hR : IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA)
              C Q (cartanFixedSubgroup θ) (compactCartanIntersection θ Q) θ hs hsi a φ rot),
            (∀ (V : Type u) [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
              (hV : Module.Finite ℂ V) (δ : Representation ℂ Mt V),
              IsPseudosphericalMType hR δ → ∃! σ : Representation ℂ Kt V,
                isSmoothHalfLevelExtension (q := nK) hV (coveredCartanInclusion hR)
                  (compactRootVectors hR) δ σ) ∧
            ∃ q : {τ : CompactType (I := IK) (K := Kt) // IsPseudosphericalCompactType hR τ} ≃
                Quotient (isIsomorphicSetoid (pseudosphericalCartanRepresentations hR).FullSubcategory),
              ∀ τ : (pseudosphericalCompactRepresentations hR).FullSubcategory,
                let res := Action.res (FGModuleCat ℂ) (coveredCartanInclusion hR)
                ∃ hres : pseudosphericalCartanRepresentations hR (res.obj τ.obj),
                  q ⟨compactTypeMk τ.obj τ.property.choose τ.property.choose_spec.1,
                    (hasCompactTypeLevelAtMost_mk (compactRootVectors hR) (1 / 2)
                      τ.obj τ.property.choose τ.property.choose_spec.1).mpr τ.property.choose_spec.2⟩ =
                    Quotient.mk _ ⟨res.obj τ.obj, hres⟩ := by
  classical
  have hGobj : Grp.mk (G.X.left.asOver (Spec R)) = G := by rfl
  have hsimple' := hG.isGeometricallyAlmostSimple
  have hsplit' := hG.hasSplitMaximalTorus
  have hsimple : IsGeometricallyAlmostSimple ℝ ℂ G := hGobj ▸ hsimple'
  have hsplit : HasSplitMaximalTorus ℝ ℂ G := hGobj ▸ hsplit'
  let : GeometricallyConnected G.X.hom := ‹GeometricallyConnected (G.X.left ↘ Spec R)›
  obtain ⟨T, hT, hSplit, hTB, hstable⟩ :=
    exists_original_compatible_splitMaximalTorus G hsimple hsplit B₀ hB ϑ hϑ θ hθ hc
  have hA := borelThetaIntersection_geometricBorel_eq_stable_splitTorus
    G T B₀ hT hSplit hB hTB ϑ hϑ θ hθ hc hstable
  exact exists_pseudospherical_extension_of_geometricallyAlmostSimple
    G T hT hSplit ϑ hϑ θ hθ (subgroupSchemePoints G B₀ S) hA hc C hp hsimple

end OriginalProposition

end Extension

end Langlands.RealCoveringGroups
