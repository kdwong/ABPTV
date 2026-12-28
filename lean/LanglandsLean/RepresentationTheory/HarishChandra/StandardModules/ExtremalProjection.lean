import LanglandsLean.RepresentationTheory.HarishChandra.Modules.ProjectedHom

/-! # A finite projection meeting a simple head and a simple socle -/

noncomputable section

open Representation Module

namespace Langlands.HarishChandra

variable {D V U : Type*} [Monoid D] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup U] [Module ℂ U]
  {π σ : Representation ℂ D V}

set_option maxHeartbeats 680000 in
/-- The full morphism space and a finite projected system have
the same uniqueness property at a standard parameter.

Blueprint: harish_chandra.extremal_projection
-/
theorem extremal_projection (T : π.IntertwiningMap σ)
    (hk : IsGreatest {C : Subrepresentation π | C ≠ ⊤} (T.ker _ _))
    (hi : IsLeast {C : Subrepresentation σ | C ≠ ⊥} (T.range _ _))
    (hl : ∀ F : π.IntertwiningMap σ, ∃! c : ℂ, F = c • T)
    (j : U →ₗ[ℂ] V) (p : V →ₗ[ℂ] U) (hp : ∀ w, p (j w) = w)
    (hc : ∀ v, T (j (p v)) = j (p (T v)))
    (u : U) (f : Dual ℂ V) (hf : f (T (j u)) ≠ 0)
    (X : End ℂ U) (hX : ∀ d w, X (p (π d (j w))) = p (σ d (j (X w))))
    (hz : f (j (X u)) = 0) : X = 0 := by
  have hn : T (j u) ≠ 0 := fun h ↦ hf (by rw [h,map_zero])
  have hg (S : Subrepresentation π) (hs : ∀ v, j v ∈ S) : S = ⊤ :=
    Classical.byContradiction fun h ↦ hn (hk.2 h (hs u))
  let B : Subrepresentation σ := {
    toSubmodule := {
      carrier := {v | ∀ d, p (σ d v) = 0}
      zero_mem' := fun _ ↦ by simp
      add_mem' := fun {v w} hv hw d ↦ by simp only [map_add,hv d,hw d,add_zero]
      smul_mem' := fun c v hv d ↦ by simp only [map_smul,hv d,smul_zero] }
    apply_mem_toSubmodule := fun d v hv a ↦ by
      simpa only [map_mul,End.mul_apply] using hv (a*d) }
  have hb : B = ⊥ := by
    by_contra he
    have h : ∀ d, p (σ d (T (j u))) = 0 := hi.2 he
      (show T (j u) ∈ T.range _ _ from ⟨j u,rfl⟩)
    have hu : p (T (j u)) = 0 := by simpa using h 1
    apply hn
    simpa only [hp,hu,map_zero] using hc (j u)
  have hs (w) (hw : ∀ d, p (σ d w) = 0) : w = 0 :=
    (show w ∈ (⊥ : Subrepresentation σ) from hb ▸ (show w ∈ B from hw))
  obtain ⟨F,hF⟩ := projected_hom π σ j p j p hg hs X hX
  obtain ⟨c,rfl,_⟩ := hl F
  have he (w) : c • T (j w) = j (X w) := hF w
  rw [← he,map_smul,smul_eq_mul] at hz
  have hc₀ := (mul_eq_zero.mp hz).resolve_right hf
  refine LinearMap.ext fun w ↦ ?_
  change X w = 0
  rw [← hp (X w),← he,hc₀,zero_smul,map_zero]

end Langlands.HarishChandra
