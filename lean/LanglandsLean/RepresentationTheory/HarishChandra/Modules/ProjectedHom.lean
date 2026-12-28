import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Analysis.Complex.Basic

/-! # Morphisms of projected representations -/

noncomputable section

open Representation Module

namespace Langlands.HarishChandra

variable {D V W U E : Type*} [Monoid D] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup E] [Module ℂ E]
  (π : Representation ℂ D V) (σ : Representation ℂ D W)
  (j : U →ₗ[ℂ] V) (p : V →ₗ[ℂ] U) (k : E →ₗ[ℂ] W) (q : W →ₗ[ℂ] E)

/-- Generation on the source and separation on the target suffice
to recover a simultaneous morphism from all projected equations.

Blueprint: harish_chandra.projected_hom
-/
theorem projected_hom (hg : ∀ S : Subrepresentation π, (∀ u, j u ∈ S) → S = ⊤)
    (hs : ∀ w, (∀ d, q (σ d w) = 0) → w = 0)
    (X : U →ₗ[ℂ] E) (hX : ∀ d u, X (p (π d (j u))) = q (σ d (k (X u)))) :
    ∃ T : π.IntertwiningMap σ, ∀ u, T (j u) = k (X u) := by
  let S : Subrepresentation π := {
    toSubmodule := {
      carrier := {v | ∃ w, ∀ d, X (p (π d v)) = q (σ d w)}
      add_mem' := by
        rintro v v' ⟨w,hw⟩ ⟨w',hw'⟩
        exact ⟨w+w',fun d ↦ by simp only [map_add,hw d,hw' d]⟩
      zero_mem' := ⟨0,fun _ ↦ by simp⟩
      smul_mem' := by
        rintro a v ⟨w,hw⟩
        exact ⟨a • w,fun d ↦ by simp only [map_smul,hw d]⟩ }
    apply_mem_toSubmodule := by
      rintro c v ⟨w,hw⟩
      exact ⟨σ c w,fun d ↦ by simpa only [map_mul, End.mul_apply] using hw (d*c)⟩ }
  have he : S = ⊤ := hg S (fun u ↦ ⟨k (X u),fun d ↦ hX d u⟩)
  have aux (v) : ∃ w, ∀ d, X (p (π d v)) = q (σ d w) :=
    (show v ∈ S from he.symm ▸ Submodule.mem_top)
  choose F hF using aux
  have hu (v w) (hw : ∀ d, X (p (π d v)) = q (σ d w)) : F v = w := by
    refine sub_eq_zero.mp (hs _ fun d ↦ ?_)
    rw [map_sub,map_sub,← hF,← hw,sub_self]
  let T : V →ₗ[ℂ] W := {
    toFun := F
    map_add' := fun v v' ↦ hu _ _ fun d ↦ by simp only [map_add,hF]
    map_smul' := fun a v ↦ hu _ _ fun d ↦ by simp only [map_smul,hF,RingHom.id_apply] }
  refine ⟨⟨T,fun d ↦ LinearMap.ext fun v ↦ ?_⟩,fun u ↦ hu _ _ fun d ↦ hX d u⟩
  exact hu (π d v) (σ d (F v)) (fun c ↦ by
    simpa only [map_mul, End.mul_apply] using hF v (c*d))

end Langlands.HarishChandra
