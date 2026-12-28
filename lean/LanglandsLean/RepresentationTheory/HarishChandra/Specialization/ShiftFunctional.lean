import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.ShiftIndependent
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Set.Countable

/-! # Linear specialization of sequences -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Formal

variable {d : ℕ → ℂ} {s : Set (ℕ → ℂ)}

/-- At most countably many solutions can lie in a countably spanned space.

Blueprint: harish_chandra.shift_functional
-/
theorem countable_parameters (hd : d 0 ≠ 0) (hs : s.Countable) :
    {z | solution d z ∈ Submodule.span ℂ s}.Countable := by
  let E := fun t : Set (ℕ → ℂ) ↦ {z | solution d z ∈ Submodule.span ℂ t}
  have hf (t : Set (ℕ → ℂ)) (ht : Set.Finite t) : (E t).Finite := by
    have := ht.to_subtype
    let v := fun z : E t ↦ solution d z.val
    have hi : LinearIndependent ℂ v :=
      (independent hd).comp _ Subtype.val_injective
    exact LinearIndependent.finite_of_le_span_finite v hi t (by rintro _ ⟨z,rfl⟩; exact z.property)
  refine ((Set.countable_ofPred_finite_subset hs).biUnion
    (fun t ht ↦ (hf t ht.1).countable)).mono ?_
  intro z hz
  obtain ⟨t,ht,he⟩ := Submodule.mem_span_finite_of_mem_span hz
  rw [Set.mem_iUnion]
  refine ⟨(t : Set _),?_⟩
  rw [Set.mem_iUnion]
  exact ⟨⟨t.finite_toSet,ht⟩,he⟩

/-- A specialization functional exists outside a countable set.

Blueprint: harish_chandra.shift_functional
-/
theorem specializing_functional (hd : d 0 ≠ 0) (hs : s.Countable) :
    ∃ S : Set ℂ, S.Countable ∧ ∀ z ∉ S, ∃ φ : Dual ℂ (ℕ → ℂ),
      φ d = 1 ∧ ∀ c ∈ Submodule.span ℂ s, φ c = z * φ (shift c) := by
  refine ⟨_,countable_parameters hd hs,fun z hz ↦ ?_⟩
  let U := (Submodule.span ℂ s).map (1 - z • shift)
  have he : U.mkQ d ≠ 0 := by
    rw [Submodule.mkQ_apply,Ne,Submodule.Quotient.mk_eq_zero]
    rintro ⟨c,hc,hf⟩
    exact hz ((eq_solution.mp hf) ▸ hc : solution d z ∈ Submodule.span ℂ s)
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one ℂ he
  refine ⟨φ.comp U.mkQ,hφ,fun c hc ↦ ?_⟩
  have hh : U.mkQ ((1 - z • shift) c) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨c,hc,rfl⟩
  have hv := congrArg φ hh
  simp only [LinearMap.sub_apply,End.one_apply,LinearMap.smul_apply,map_sub,map_smul,
    smul_eq_mul,map_zero] at hv
  exact sub_eq_zero.mp hv

end Langlands.HarishChandra.Formal
