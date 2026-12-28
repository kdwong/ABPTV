import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.CommonEigenform

/-! # Joint eigenforms on a line of grading elements -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Jacquet

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {U : Submodule ℂ V}
  [Module.Finite ℂ (V ⧸ U)] {A B : End ℂ V}

/-- A weight of a linear combination is obtained from a pair of
simultaneous weights on the same quotient.

Blueprint: harish_chandra.pencil_eigenform
-/
theorem pencil_eigenform (hc : ∀ v, A (B v) = B (A v))
    (hA : ∀ v ∈ U, A v ∈ U) (hB : ∀ v ∈ U, B v ∈ U)
    {χ t : ℂ} {f : Dual ℂ V} (hf : f ≠ 0) (hu : ∀ v ∈ U, f v = 0)
    (he : ∀ v, f ((A + t • B) v) = χ • f v) :
    ∃ (μ η : ℂ) (g : Dual ℂ V), g ≠ 0 ∧ (∀ v ∈ U, g v = 0) ∧
      (∀ v, g (A v) = μ • g v) ∧ (∀ v, g (B v) = η • g v) ∧ μ + t * η = χ := by
  let F (z : ℂ × ℂ) := z.1 • A + z.2 • B
  have hs (z) (v) (hv : v ∈ U) : F z v ∈ U :=
    U.add_mem (U.smul_mem _ (hA _ hv)) (U.smul_mem _ (hB _ hv))
  have hl (i j v) : F i (F j v) = F j (F i v) := by
    simp only [F,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,smul_add,hc,
      smul_smul,mul_comm j.1 i.1,mul_comm j.2 i.2,mul_comm j.2 i.1,mul_comm j.1 i.2]
    abel
  obtain ⟨η,g,hg,hg',h,hχ⟩ := common_eigenform F hl U hs (1,t) hf hu
    (by simpa only [F,one_smul] using he)
  have ha (v) : g (A v) = η (1,0) • g v := by simpa [F] using h (1,0) v
  have hb (v) : g (B v) = η (0,1) • g v := by simpa [F] using h (0,1) v
  refine ⟨_,_,g,hg,hg',ha,hb,smul_left_injective ℂ hg ?_⟩
  refine LinearMap.ext fun v ↦ ?_
  simpa only [F,one_smul,hχ,LinearMap.add_apply,LinearMap.smul_apply,map_add,map_smul,
    ha,hb,add_smul,smul_smul] using h (1,t) v

end Langlands.HarishChandra.Jacquet
