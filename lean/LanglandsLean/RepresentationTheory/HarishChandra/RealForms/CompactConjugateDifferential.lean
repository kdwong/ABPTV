import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.CompactRealForm

/-! # Infinitesimal compact actions and conjugate-linear equivalence -/

noncomputable section

open Langlands.RealCoveringGroups Module
open scoped ComplexConjugate

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K V W g J : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g] [Fintype J]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ End ℂ V}
  {τ : Representation ℂ K W} {d : g →ₗ⁅ℂ⁆ End ℂ W}
  {P : HarishChandraPair K g} {Z : J → P.group.Lie}

set_option maxHeartbeats 1600000 in
/-- A conjugate-linear intertwiner for the real group also intertwines its
infinitesimal action on the given real directions.

Blueprint: harish_chandra.compact_conjugate_differential
-/
theorem CompactRealForm.conjugate_differential (M : CompactRealForm P.group Z)
    (hv : IsGKModule P ρ σ) (hw : IsGKModule P τ d)
    (T : V →ₗ⋆[ℂ] W) (ht : ∀ k v, T (ρ (M.a k) v) = τ (M.a k) (T v))
    (j) (v) : T (σ (P.embedding (Z j)) v) = d (P.embedding (Z j)) (T v) := by
  apply sub_eq_zero.mp
  refine (Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun l ↦ ?_
  let m : Dual ℂ V :=
    { toFun := fun v ↦ conj (l (T v))
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  obtain ⟨a,ha,h₁⟩ := hv.2.2 (Z j) v m
  obtain ⟨b,hb,h₂⟩ := hw.2.2 (Z j) (T v) l
  obtain ⟨γ,_,hγ⟩ := M.paths.tangent 1 j
  have h (f) : HasDerivAt (fun t ↦ P.group.point (M.a (γ t)) f)
      (P.group.tangent (Z j) f) 0 := by
    have h' := hγ f
    change HasDerivAt _ (P.group.point (M.a 1) ((Z j).val f)) 0 at h'
    rw [map_one,P.group.point_one] at h'
    exact h'
  have he : (fun t ↦ P.group.point (M.a (γ t)) a) =
      Complex.conjCLE ∘ (fun t ↦ P.group.point (M.a (γ t)) b) := by
    funext t
    rw [Function.comp_apply,ha,hb]
    change conj (l (T (ρ (M.a (γ t)) v))) = _
    rw [ht]
    rfl
  have h₃ := h a
  rw [he,h₁] at h₃
  have h₄ := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (h b)
  rw [h₂] at h₄
  rw [map_sub,sub_eq_zero]
  exact Complex.conjCLE.injective (h₃.unique h₄)

end Langlands.HarishChandra.Jacquet
