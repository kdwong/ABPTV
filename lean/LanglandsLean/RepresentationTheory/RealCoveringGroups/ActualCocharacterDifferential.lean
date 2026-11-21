import LanglandsLean.RepresentationTheory.RealCoveringGroups.AssociatedCartanDifferential

/-!
# Actual cocharacter differentials and lattice lifts
Home: `unitary_shimura.associated_root_datum_and_cartan_image`.
No integral saturation of the cocharacter lattice is used.
-/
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
local instance actualCocharDiffOver (A : Grp (Over S)) : A.X.left.Over S := ⟨A.X.hom⟩
local instance actualCocharDiffGrp (A : Grp (Over S)) : GrpObj (A.X.left.asOver S) := A.grp
local instance actualCocharDiffTopology (A : Grp (Over S)) : TopologicalSpace (pt ⟶ A.X) := realPointsTopology A.X.left
local instance actualCocharDiffCharts (A : Grp (Over S)) [IsAffine A.X.left] [Smooth (A.X.left ↘ S)] :
    ChartedSpace (Model A) (pt ⟶ A.X) := realPointsChartedSpace A.X.left
local instance actualCocharDiffLie (A : Grp (Over S)) [IsAffine A.X.left] [Smooth (A.X.left ↘ S)] :
    LieGroup (Chart A) ∞ (pt ⟶ A.X) := realPoints_lieGroup A.X.left
local instance actualCocharDiffComm (A : Grp (Over S)) [IsCommMonObj A.X] : CommGroup (CocharacterGroup R A) :=
  inferInstanceAs (CommGroup (𝔾ₘ R ⟶ A))
variable (A : Grp (Over S)) [IsAffine A.X.left] [Smooth (A.X.left ↘ S)]
    [IsCommMonObj A.X]

omit [IsCommMonObj A.X] in
private theorem smooth_cocharacter (c : CocharacterGroup R A) :
    ContMDiff 𝓘(ℝ, ℝ) (Chart A) ∞ (cocharacterRealMap c) := by
  let : TopologicalSpace (points ℝ A.X.left ℝ) := realPointsTopology A.X.left
  let : ChartedSpace (Model A) (points ℝ A.X.left ℝ) := realPointsChartedSpace A.X.left
  let : LieGroup (Chart A) ∞ (points ℝ A.X.left ℝ) := realPoints_lieGroup A.X.left
  exact contMDiff_cocharacterRealMap A.X.left c

set_option backward.isDefEq.respectTransparency false in
/-- Differentiation of actual algebraic cocharacters is additive. -/
theorem cocharacterTangent_mul (c d : CocharacterGroup R A) :
    cocharacterTangent (c * d) = cocharacterTangent c + cocharacterTangent d := by
  have h : (cocharacterRealMap (c * d) : ℝˣ → (pt ⟶ A.X)) =
      fun t ↦ cocharacterRealMap c t * cocharacterRealMap d t := by
    funext t
    change gmRealPoint t ≫ (c * d).hom.hom = _
    change gmRealPoint t ≫ (c.hom.hom * d.hom.hom) = _
    exact MonObj.comp_mul _ _ _
  unfold cocharacterTangent
  rw [h]
  exact mfderiv_mul_of_eq_one (cocharacterRealMap c) (cocharacterRealMap d)
    (smooth_cocharacter A c) (smooth_cocharacter A d)
    (map_one _) (map_one _) (1 : ℝ)

/-- The integral differential on the existing cocharacter group. -/
def cocharacterIntegralDifferential : Additive (CocharacterGroup R A) →ₗ[ℤ] Model A :=
  AddMonoidHom.toIntLinearMap {
    toFun c := cocharacterTangent c.toMul
    map_zero' := by
      have h := cocharacterTangent_mul A (1 : CocharacterGroup R A) 1
      simpa using (add_left_cancel (a := cocharacterTangent (1 : CocharacterGroup R A))
        (by simpa using h.symm))
    map_add' := fun c d ↦ cocharacterTangent_mul A c.toMul d.toMul }

set_option backward.isDefEq.respectTransparency false in
/-- Algebraic cocharacters are determined by their unit tangent vector. -/
theorem cocharacterIntegralDifferential_injective :
    Function.Injective (cocharacterIntegralDifferential A) := by
  let : T2Space (pt ⟶ A.X) := realPoints_t2Space A.X.left
  intro c d h
  change c.toMul = d.toMul
  exact cocharacter_ext_of_mfderiv_apply_eq
    (smooth_cocharacter A c.toMul)
    (smooth_cocharacter A d.toMul) h

/-- A specified family in an injective differential lifts its generated integral
lattice. This does not assert that the family spans the entire target lattice. -/
theorem exists_lift_span_through_injective
    {U V I : Type*} [AddCommGroup U] [AddCommGroup V]
    (δ : U →ₗ[ℤ] V) (hδ : Function.Injective δ)
    (v : I → V) (c : I → U) (hc : ∀ i, δ (c i) = v i) :
    ∃ κ : Submodule.span ℤ (Set.range v) →ₗ[ℤ] U,
      Function.Injective κ ∧
      (∀ x, δ (κ x) = x.val) ∧
      (∀ i, κ ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩ = c i) := by
  have hs : Submodule.span ℤ (Set.range v) ≤ δ.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨c i, hc i⟩
  let κ := (LinearEquiv.ofInjective δ hδ).symm.toLinearMap.comp
    ((Submodule.span ℤ (Set.range v)).subtype.codRestrict δ.range (fun x ↦ hs x.property))
  have hk (x) : δ (κ x) = x.val := by
    exact congrArg Subtype.val ((LinearEquiv.ofInjective δ hδ).apply_symm_apply
      ⟨x.val, hs x.property⟩)
  refine ⟨κ, ?_, hk, ?_⟩
  · intro x y h
    apply Subtype.ext
    rw [← hk x, ← hk y, h]
  · intro i
    apply hδ
    rw [hk, hc]
end Langlands.RealCoveringGroups



