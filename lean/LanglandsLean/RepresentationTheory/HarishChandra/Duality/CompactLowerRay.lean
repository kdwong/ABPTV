import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.FrameLowerRay
import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.CompactRealForm

/-! # A lower ray in the ordinary quotient of the finite contragredient -/

noncomputable section

open Module Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K J V g u : Type*} [Group K] [Fintype J] [DecidableEq J]
  [AddCommGroup V] [Module ℂ V] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u] [Module.Finite ℂ u] [LieModule.IsNilpotent u u]
  {P : HarishChandraPair K g} {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ End ℂ V}
  {Z : J → P.group.Lie} {X : J → g} {α : J → ℝ} {a : g} {χ : ℂ}
  {i : u →ₗ⁅ℂ⁆ g}

set_option quotPrecheck false

local notation "Y" => (finitePart ρ.dual).toSubmodule

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1800000 in
/-- Comparison of ordinary exponents under the compact realization conditions.

Blueprint: harish_chandra.compact_lower_ray
-/
theorem compact_lower_ray (h : IsGKModule P ρ σ) (M : CompactRealForm P.group Z)
    (q : Dual ℂ V) (hq : q ≠ 0) (he : ∀ v, q (σ a v) = χ • q v)
    (hα : ∀ s, 0 ≤ α s) (hX : ∀ s, ⁅a,X s⁆ = -(α s : ℂ) • X s)
    (hi : Submodule.span ℂ (Set.range i) =
      Submodule.span ℂ (Set.range fun s : {s // 0 < α s} ↦ X s.val))
    (hg : IsFinitelyGeneratedLieAction ((dualLie h).comp i))
    {d : P.group.Coord} (hd : P.group.point 1 d = 1)
    (hF : RegularFrame (compactRestriction M.a M.continuous) 1 (fun j ↦ (Z j).val)
      ((LinearMap.mulLeft ℂ d).comp (inverseCoefficient h.1 q)) (σ a - χ • (1 : End ℂ V))
      (fun s ↦ σ (X s))) :
    ∃ t : ℝ, 0 ≤ t ∧ ∃ g : Dual ℂ Y, g ≠ 0 ∧
      (∀ w ∈ power (Set.range ((dualLie h).comp i)) 1, g w = 0) ∧
      ∀ w, g (dualLie h (-a) w) = (χ - t) • g w := by
  let A := σ a - χ • (1 : End ℂ V)
  let T := fun s : {s // 0 < α s} ↦ dualLie h (X s.val)
  have hB (s : J) (v : V) :
      σ (X s) (A v) = A (σ (X s) v) + (α s : ℂ) • σ (X s) v := by
    have hh := congrArg σ (hX s)
    rw [σ.map_lie, Ring.lie_def,map_smul,neg_smul] at hh
    have hv := LinearMap.congr_fun hh v
    rw [LinearMap.sub_apply,End.mul_apply,End.mul_apply,LinearMap.neg_apply,
      LinearMap.smul_apply] at hv
    unfold A
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,End.one_apply,map_sub,map_smul]
    have hz : σ (X s) (σ a v) = σ a (σ (X s) v) + (α s : ℂ) • σ (X s) v := by
      rw [sub_eq_iff_eq_add.mp hv]
      abel
    rw [hz]
    abel
  have ht := congrArg (Submodule.map (dualLie h).toLinearMap) hi
  rw [Submodule.map_span,Submodule.map_span,← Set.range_comp,← Set.range_comp] at ht
  have hl := compactMean_left M.a M.continuous M.μ M.dense
  refine hF.lower_ray (T := T) (C := dualLie h (-a)) P.group.finiteType M.conjugate
    (compact_separates _ _ M.injective) M.paths M.μ (p := compactSup M.a M.continuous)
    (fun _ ↦ rfl) (m := compactMean M.a M.continuous M.μ) (fun _ ↦ rfl)
    (fun j ↦ compactMean_derivative _ _ _ M.dense (Z j)) hα hB q hq ?_ ?_
    (Y).subtype Subtype.val_injective ?_ ?_ ?_ ht hg
  · intro v
    change P.group.point (M.a 1) (d * inverseCoefficient h.1 q v) = q v
    rw [map_one,map_mul,hd,one_mul,inverseCoefficient_point,inv_one,map_one,End.one_apply]
  · intro v
    rw [LinearMap.sub_apply,LinearMap.smul_apply,End.one_apply,map_sub,map_smul,he,sub_self]
  · intro f
    exact ⟨⟨_,weighted_finite h.1 q _ hl d f⟩,rfl⟩
  · intro y
    apply LinearMap.ext
    intro v
    change -y.val (σ (-a) v) - χ • y.val v = y.val (A v)
    unfold A
    rw [map_neg,LinearMap.neg_apply,map_neg,neg_neg,LinearMap.sub_apply,
      LinearMap.smul_apply,End.one_apply,map_sub,map_smul]
  · exact fun s ↦ ⟨s.val,s.property,fun _ ↦ rfl⟩

end Langlands.HarishChandra.Jacquet
