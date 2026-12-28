import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Complex.Basic

/-! # Separation of a finite-dimensional family of linear forms -/

noncomputable section

namespace Langlands.HarishChandra.Casimir

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Restriction to a suitable finite-dimensional subspace detects zero on
a finite-dimensional family of forms.

Blueprint: harish_chandra.finite_separating_space
-/
theorem finite_separating_space (S : Submodule ℂ (Module.Dual ℂ V)) [Module.Finite ℂ S] :
    ∃ L : Submodule ℂ V, Module.Finite ℂ L ∧
      ∀ f ∈ S, (∀ x ∈ L, f x = 0) → f = 0 := by
  let q := S.subtype.dualMap.comp (Module.Dual.eval ℂ V)
  obtain ⟨s,hs⟩ := q.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩))
  refine ⟨LinearMap.range s, inferInstance, fun f hf hz ↦ ?_⟩
  ext v
  have hh : q (s (q.rangeRestrict v)) = q v :=
    congrArg Subtype.val (LinearMap.congr_fun hs (q.rangeRestrict v))
  have he : f (s (q.rangeRestrict v)) = f v := LinearMap.congr_fun hh ⟨f,hf⟩
  exact he.symm.trans (hz _ ⟨_,rfl⟩)

end Langlands.HarishChandra.Casimir
