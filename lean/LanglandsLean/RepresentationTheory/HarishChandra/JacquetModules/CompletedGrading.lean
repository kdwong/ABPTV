import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetLifting
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.FiniteGrading

/-! # Locally finite vectors of the completed grading -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Jacquet

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {A : End ℂ V} {N : Set (End ℂ V)}
  (ha : ∀ n, power N n ≤ (power N n).comap A)

/-- The grading operator on the inverse limit.

Blueprint: harish_chandra.completed_grading
-/
def completedGrading : End ℂ (completion N) :=
  of_maps (fun n ↦ ((power N n).mapQ (power N n) A (ha n)).comp (component N n))
    (fun i j hij z ↦ by
      obtain ⟨v,hv⟩ := (power N j).mkQ_surjective (component N j z)
      rw [LinearMap.comp_apply,LinearMap.comp_apply,← compatible z hij,← hv,Submodule.factor_mk]
      change Submodule.factor _ ((power N j).mkQ (A v)) = (power N i).mkQ (A v)
      rw [Submodule.factor_mk])

/-- The Jacquet space defined using a single grading.

Blueprint: harish_chandra.completed_grading
-/
abbrev finiteJacquet : Submodule ℂ (completion N) :=
  finiteFor (completedGrading ha)

/-- The weight vectors defined by congruences are precisely
the eigenvectors of the grading on the inverse limit.

Blueprint: harish_chandra.completed_grading
-/
theorem weightSpace_iff {χ : ℂ} {z : completion N} :
    z ∈ weightSpace ha χ ↔ completedGrading ha z = χ • z := by
  simp only [weightSpace,Submodule.mem_iInf,LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
  constructor
  · intro h
    exact ext fun n ↦ by rw [map_smul]; exact h n
  · intro h n
    change component N n (completedGrading ha z) = χ • component N n z
    rw [h,map_smul]

end Langlands.HarishChandra.Jacquet
