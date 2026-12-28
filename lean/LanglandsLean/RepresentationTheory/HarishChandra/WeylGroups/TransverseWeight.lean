import LanglandsLean.RepresentationTheory.HarishChandra.BruhatDecomposition.InverseCommutator

/-! # Negative transverse words on a Bruhat cell -/

noncomputable section

open scoped Classical
open Module RootPairing TauCeti

namespace Langlands.RealCoveringGroups.Bruhat

variable {ι X Y U : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [Ring U] [Algebra ℂ U]
  {P : RootPairing ι ℝ X Y} {b : P.Base} {J : Set ι} {w : P.weylGroup}
  {x : Dual ℝ X} {h : U}

set_option maxHeartbeats 650000 in
/-- Every nonconstant transverse monomial on the identity cell has
positive degree in a direction outside the Levi.

Blueprint: unitary_shimura.transverse_weight
-/
theorem transverse_weight (l : List U)
    (hl : ∀ Z ∈ l, ∃ (i : ι) (r : ℕ), 0 < r ∧ b.IsPos i ∧
      b.IsPos (P.weylGroupToPerm w⁻¹ i) ∧
      P.root (P.weylGroupToPerm w⁻¹ i) ∉ Submodule.span ℝ (P.root '' J) ∧
      h * Z - Z * h = (-(((r : ℝ) * x (P.root i) : ℝ) : ℂ)) • Z) :
    ∃ β : ι → ℕ, (∀ i, β i ≠ 0 → b.IsPos i) ∧
      (w = 1 → l ≠ [] → ∃ i, β i ≠ 0 ∧ P.root i ∉ Submodule.span ℝ (P.root '' J)) ∧
      h * l.prod - l.prod * h = (-((∑ i, (β i : ℝ) * x (P.root i) : ℝ) : ℂ)) • l.prod := by
  induction l with
  | nil =>
    refine ⟨fun _ ↦ 0, ?_, ?_, ?_⟩ <;> simp
  | cons z l ih =>
    obtain ⟨j,r,hr,hj,_,hn,hz⟩ := hl z List.mem_cons_self
    obtain ⟨β,hβ,_,hprod⟩ := ih (fun Z hZ ↦ hl Z (List.mem_cons_of_mem _ hZ))
    let γ := fun i ↦ (if i = j then r else 0) + β i
    refine ⟨γ, ?_, ?_, ?_⟩
    · intro i hi
      by_cases h : i = j
      · exact h.symm ▸ hj
      exact hβ i (by simpa [γ,h] using hi)
    · intro hw _
      refine ⟨j, by simp [γ,hr.ne'], ?_⟩
      simpa [hw] using hn
    · have he : ∑ i, (γ i : ℝ) * x (P.root i) =
          (r : ℝ) * x (P.root j) + ∑ i, (β i : ℝ) * x (P.root i) := by
        simp only [γ,Nat.cast_add,apply_ite Nat.cast,Nat.cast_zero,add_mul,
          ite_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
      rw [he, Complex.ofReal_add, neg_add, List.prod_cons]
      exact commutator_mul hz hprod

end Langlands.RealCoveringGroups.Bruhat
