import LanglandsLean.RepresentationTheory.RealCoveringGroups.ActualCocharacterDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AssociatedPositiveCartanImage

/-! Home: `unitary_shimura.associated_root_datum_and_cartan_image`. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Scheme Opposite Module
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold
namespace Langlands.RealCoveringGroups
local notation "R" => CommRingCat.of ℝ
local notation "S" => Spec R
local notation "pt" => specOver ℝ ℝ
local notation "Model" Q:arg => (Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)
local notation "Chart" Q:arg => 𝓘(ℝ, Model Q)
local instance actualPosOver (A : Grp (Over S)) : A.X.left.Over S := ⟨A.X.hom⟩
local instance actualPosGrp (A : Grp (Over S)) : GrpObj (A.X.left.asOver S) := A.grp
local instance actualPosTopology (A : Grp (Over S)) : TopologicalSpace (pt ⟶ A.X) := realPointsTopology A.X.left
local instance actualPosCharts (A : Grp (Over S)) [IsAffine A.X.left] [Smooth (A.X.left ↘ S)] :
    ChartedSpace (Model A) (pt ⟶ A.X) := realPointsChartedSpace A.X.left
local instance actualPosLie (A : Grp (Over S)) [IsAffine A.X.left] [Smooth (A.X.left ↘ S)] :
    LieGroup (Chart A) ∞ (pt ⟶ A.X) := realPoints_lieGroup A.X.left
local instance actualPosComm (A : Grp (Over S)) [IsCommMonObj A.X] : CommGroup (CocharacterGroup R A) :=
  inferInstanceAs (CommGroup (𝔾ₘ R ⟶ A))
local instance actualPosTopGroup (A : Grp (Over S)) [IsAffine A.X.left] :
    IsTopologicalGroup (pt ⟶ A.X) := realPoints_isTopologicalGroup (G := A.X.left)
variable {A B : Grp (Over S)} [IsAffine A.X.left] [IsAffine B.X.left]
  [Smooth (A.X.left ↘ S)] [Smooth (B.X.left ↘ S)]

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the actual unit tangent of a cocharacter. -/
theorem actual_cartanMapDifferential_cocharacter (f : A ⟶ B) (c : CocharacterGroup R A) :
    cartanMapDifferential f (cocharacterTangent c) = cocharacterTangent (c ≫ f) := by
  let fR : (pt ⟶ A.X) →* (pt ⟶ B.X) := ((yonedaGrp.map f).app (op pt)).hom
  have hf : ContMDiff (Chart A) (Chart B) ∞ fR := by
    let g := f.hom.hom.left
    let : g.IsOver S := ⟨Over.w f.hom.hom⟩
    let : IsMonHom (g.asOver S) := by
      change IsMonHom f.hom.hom
      infer_instance
    exact contMDiff_realPointsMap A.X.left g
  have hc : ContMDiff 𝓘(ℝ, ℝ) (Chart A) ∞ (cocharacterRealMap c) := by
    let : TopologicalSpace (points ℝ A.X.left ℝ) := realPointsTopology A.X.left
    let : ChartedSpace (Model A) (points ℝ A.X.left ℝ) := realPointsChartedSpace A.X.left
    let : LieGroup (Chart A) ∞ (points ℝ A.X.left ℝ) := realPoints_lieGroup A.X.left
    exact contMDiff_cocharacterRealMap A.X.left c
  have he : fR ∘ cocharacterRealMap c = cocharacterRealMap (c ≫ f) := by
    funext t
    change cocharacterRealMap c t ≫ f.hom.hom = cocharacterRealMap (c ≫ f) t
    simp only [cocharacterRealMap_apply, Category.assoc]
    rfl
  have hd := mfderiv_comp_apply_of_eq (1 : ℝˣ)
    (hf.mdifferentiableAt (x := (1 : pt ⟶ A.X)) (by simp))
    (hc.mdifferentiableAt (by simp)) (map_one (cocharacterRealMap c)) (1 : ℝ)
  rw [he] at hd
  exact hd.symm

set_option backward.isDefEq.respectTransparency false in
/-- Lifting twice a tangent-spanning family of integral cocharacters forces
surjectivity of the real differential; no target lattice saturation is used. -/
theorem actual_cartanMapDifferential_surjective_of_twice_lifts
    [IsCommMonObj B.X] {L I : Type*} [AddCommGroup L]
    (f : A ⟶ B) (κ : L →ₗ[ℤ] Additive (CocharacterGroup R B)) (v : I → L)
    (hspan : Submodule.span ℝ (Set.range fun i ↦ cocharacterTangent (κ (v i)).toMul) = ⊤)
    (hlift : ∀ i, ∃ c : CocharacterGroup R A, c ≫ f = (κ ((2 : ℤ) • v i)).toMul) :
    Function.Surjective (cartanMapDifferential f) := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← hspan]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  obtain ⟨c, hc⟩ := hlift i
  have hd : cartanMapDifferential f (cocharacterTangent c) =
      (2 : ℝ) • cocharacterTangent (κ (v i)).toMul := by
    rw [actual_cartanMapDifferential_cocharacter, hc]
    have h := (cocharacterIntegralDifferential B).map_smul (2 : ℤ) (κ (v i))
    rw [map_smul] 
    simpa [cocharacterIntegralDifferential, two_smul] using h
  refine ⟨(2 : ℝ)⁻¹ • cocharacterTangent c, ?_⟩
  rw [map_smul, hd, smul_smul]
  norm_num

set_option backward.isDefEq.respectTransparency false in
/-- The actual positive Cartan image from twice-lifts, without an original root datum. -/
theorem actual_positiveCartan_image_of_twice_lifts
    [IsCommMonObj B.X] {L I : Type*} [AddCommGroup L]
    (hA : IsSplitTorus ℝ A) (hB : IsSplitTorus ℝ B)
    (f : A ⟶ B) (κ : L →ₗ[ℤ] Additive (CocharacterGroup R B)) (v : I → L)
    (hspan : Submodule.span ℝ (Set.range fun i ↦ cocharacterTangent (κ (v i)).toMul) = ⊤)
    (hlift : ∀ i, ∃ c : CocharacterGroup R A, c ≫ f = (κ ((2 : ℤ) • v i)).toMul) :
    (Subgroup.connectedComponentOfOne (pt ⟶ A.X)).map
      ((yonedaGrp.map f).app (op pt)).hom = Subgroup.connectedComponentOfOne (pt ⟶ B.X) := by
  exact map_splitTorus_identityComponent_of_surjective_differential hA hB f
    (actual_cartanMapDifferential_surjective_of_twice_lifts f κ v hspan hlift)
/-- The even-pairing radical always contains twice the whole lattice. -/
theorem two_smul_mem_range_of_even_pairing_range
    {L L' : Type*} [AddCommGroup L] [AddCommGroup L']
    (ψ : L' →ₗ[ℤ] L) (B : LinearMap.BilinForm ℤ L)
    (hψ : ∀ x, x ∈ ψ.range ↔ ∀ y, (2 : ℤ) ∣ B x y) (x : L) :
    (2 : ℤ) • x ∈ ψ.range := by
  apply (hψ _).mpr
  intro y
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact dvd_mul_right 2 (B x y)
end Langlands.RealCoveringGroups



