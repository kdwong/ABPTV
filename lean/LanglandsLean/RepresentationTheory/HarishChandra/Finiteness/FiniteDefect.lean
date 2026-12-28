import LanglandsLean.RepresentationTheory.HarishChandra.Modules.CompactEnlargement
import LanglandsLean.RepresentationTheory.HarishChandra.Families.RegularSpan
import Mathlib.RingTheory.Finiteness.Bilinear

/-! # Uniform control of finite-dimensional errors -/

noncomputable section

open Module Langlands.RealCoveringGroups

namespace Langlands.HarishChandra

variable {K V M g : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup g] [Module ℂ g]
  {ρ : Representation ℂ K V} {φ : V →ₗ[ℂ] M} {T : End ℂ M}
  {U S : Submodule ℂ V} {b : Set g}

private theorem finite_product [Module.Finite ℂ g] [Module.Finite ℂ S]
    (D : g →ₗ[ℂ] End ℂ V) :
    Module.Finite ℂ (Submodule.map₂ D ⊤ S) := by
  exact Module.Finite.iff_fg.mpr
    (Submodule.FG.map₂ _ (Module.Finite.iff_fg.mp inferInstance) (Module.Finite.iff_fg.mp inferInstance))

set_option maxHeartbeats 650000 in
/-- It suffices to check the exact scalar equations on a subspace of finite codimension.

Blueprint: harish_chandra.finite_defect
-/
theorem finite_defect [Module.Finite ℂ g] [Module.Finite ℂ S]
    (h : IsLocallyFinite ρ) (v₀ : V)
    (L D : g →ₗ[ℂ] End ℂ V) (ht : Function.Injective T)
    (hS : U ⊔ S = ⊤) (hφ : ∀ v ∈ S, φ v = 0)
    (hL : ∀ Y ∈ b, ∀ v, φ (L Y v) ∈ (LinearMap.range φ).map T)
    (he : ∀ Y ∈ b, ∃ c : ℂ, ∀ v ∈ U,
      φ (L Y v) + T (φ ((D Y - c • 1) v)) = 0) :
    ∃ F : Submodule ℂ M, Module.Finite ℂ F ∧ F ≤ LinearMap.range φ ∧
      (∀ k, φ (ρ k v₀) ∈ F) ∧ ∀ Y ∈ b, ∃ c : ℂ, ∀ v,
        φ (L Y v) + T (φ ((D Y - c • 1) v)) ∈ F.map T := by
  obtain ⟨W,hw,hW⟩ := h v₀
  let A := Submodule.map₂ L ⊤ S
  let B := Submodule.map₂ D ⊤ S
  let J := (A.map φ).comap T ⊓ LinearMap.range φ
  have : Module.Finite ℂ A := finite_product L
  have : Module.Finite ℂ B := finite_product D
  have hJ : Module.Finite ℂ J := by
    let u : J →ₗ[ℂ] A.map φ := (T.comp J.subtype).codRestrict _ fun x ↦ x.property.1
    exact Module.Finite.of_injective u fun x y hxy ↦ Subtype.ext (ht (congrArg Subtype.val hxy))
  let R := W.toSubmodule ⊔ B
  let F := R.map φ ⊔ J
  have ha : Module.Finite ℂ R := by unfold R; infer_instance
  have hf : Module.Finite ℂ F := by unfold F; infer_instance
  refine ⟨F,hf,sup_le (fun _ h ↦ ?_) inf_le_right,fun k ↦ ?_,fun Y hY ↦ ?_⟩
  · obtain ⟨v,_,rfl⟩ := h
    exact LinearMap.mem_range_self _ _
  · exact Submodule.mem_sup_left (Submodule.mem_map_of_mem
      (Submodule.mem_sup_left (W.apply_mem_toSubmodule k hw)))
  obtain ⟨c,hc⟩ := he Y hY
  refine ⟨c,fun v ↦ ?_⟩
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp
    (show v ∈ U ⊔ S from hS.symm ▸ Submodule.mem_top)
  rw [map_add,map_add,map_add,map_add,map_add,add_add_add_comm,hc x hx,zero_add]
  apply Submodule.add_mem
  · obtain ⟨w,hw,hw'⟩ := hL Y hY y
    refine ⟨w,Submodule.mem_sup_right (show w ∈ J from ⟨?_,hw⟩),hw'⟩
    change T w ∈ A.map φ
    rw [hw']
    exact Submodule.mem_map_of_mem (Submodule.apply_mem_map₂ _ Submodule.mem_top hy)
  · apply Submodule.mem_map_of_mem
    rw [LinearMap.sub_apply,LinearMap.smul_apply,End.one_apply,map_sub,map_smul,hφ y hy,
      smul_zero,sub_zero]
    exact Submodule.mem_sup_left (Submodule.mem_map_of_mem (Submodule.mem_sup_right
      (Submodule.apply_mem_map₂ _ Submodule.mem_top hy)))

end Langlands.HarishChandra
