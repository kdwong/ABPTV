import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetEigenforms

/-! # The largest proper submodule detected by an ordinary eigenform -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Jacquet

variable {D V : Type*} [Monoid D] [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ D V} {M : Set D} {a : D} {χ : ℂ}

/-- An exponent occurring only on the full module detects its
greatest proper submodule by the common kernel of the translates.

Blueprint: harish_chandra.eigenform_head
-/
theorem eigenform_head
    (h : eigenforms π M a χ ≠ ⊥)
    (hv : ∀ C : Subrepresentation π, C ≠ ⊤ → eigenforms C.toRepresentation M a χ = ⊥) :
    ∃ U : Subrepresentation π, IsGreatest {C : Subrepresentation π | C ≠ ⊤} U := by
  obtain ⟨f,hf,hne⟩ := (Submodule.ne_bot_iff _).mp h
  let S := ⨅ u, LinearMap.ker (f.comp (π u))
  have hs (v : V) : v ∈ S ↔ ∀ u, f (π u v) = 0 := by
    simp only [S,Submodule.mem_iInf,LinearMap.mem_ker,LinearMap.comp_apply]
  let U : Subrepresentation π := ⟨S,fun d v h ↦ (hs _).mpr fun u ↦ by
    rw [← End.mul_apply,← map_mul]
    exact (hs _).mp h _⟩
  refine ⟨U,?_,?_⟩
  · intro he
    apply hne
    refine LinearMap.ext fun v ↦ ?_
    have hz := (hs v).mp (show v ∈ U by rw [he]; exact Submodule.mem_top) 1
    rwa [map_one,End.one_apply] at hz
  · intro C hc
    have hz : f.comp C.toSubmodule.subtype ∈ eigenforms C.toRepresentation M a χ := by
      obtain ⟨hn,ha⟩ := mem_eigenforms.mp hf
      exact ⟨fun n h v ↦ hn n h v.val,fun v ↦ ha v.val⟩
    rw [hv C hc] at hz
    have he : f.comp C.toSubmodule.subtype = 0 := hz
    intro v h
    exact (hs v).mpr fun u ↦ LinearMap.congr_fun he ⟨_,C.apply_mem_toSubmodule u h⟩

end Langlands.HarishChandra.Jacquet
