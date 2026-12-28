import LanglandsLean.RepresentationTheory.HarishChandra.BruhatDecomposition.CellFiltration
import LanglandsLean.RepresentationTheory.HarishChandra.BruhatDecomposition.CellCommutator
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.InversionDegrees
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.TransverseWeight

/-! # From the localized tensor action to shifted Levi maps -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module

namespace Langlands.RealCoveringGroups.Bruhat

open HarishChandra.Jacquet

variable {ι X Y E D : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup D] [Module ℂ D]
  {P : RootPairing ι ℝ X Y} {b : P.Base} {J : Set ι}
  {m : ι → ℝ} {ξ ρM : X} {x : Dual ℝ X}
  {H : Dual ℝ X → End ℂ E} {N : Set (End ℂ E)} {A : End ℂ D}
  {U₀ : Submodule ℂ D}

set_option maxHeartbeats 1800000 in
/-- A localized term is of order zero on the identity cell or has
the precise shift in the Bruhat expansion.

Blueprint: unitary_shimura.cell_shift
-/
theorem IsCellTerm.shift {L : Submodule ℂ (Dual ℂ D)} {j : Dual ℂ E →ₗ[ℂ] Dual ℂ D}
    (h : IsCellTerm P b J m ξ ρM x H N A L U₀ j) :
    (torsion N).map j ≤ L ⊔ U₀.dualAnnihilator ∨
    IsShiftedLeviMap P b J m ξ ρM x H N A (L ⊔ U₀.dualAnnihilator) j := by
  cases h with
  | @of_word w hw S _ R _ _ α r k hα _ hm a e he U _ _ h l hl c hc T hT h₀ =>
    by_cases hzero : w = 1 ∧ l = []
    · left
      rintro _ ⟨f,hf,rfl⟩
      rw [hzero.2,List.prod_nil]
      exact h₀ hzero.1 f hf
    right
    obtain ⟨γ,hγ,hout,hp⟩ := transverse_weight l hl
    obtain ⟨η,hη,hs⟩ := inversion_degrees x α r k hα hm
    let d := ∑ i, (γ i : ℝ) * x (P.root i)
    let y := ∑ i, (η i : ℝ) * x (P.root i)
    refine ⟨w,fun i ↦ γ i + η i,c - (d : ℂ) - ((x (inversionShift P b m w) + y : ℝ) : ℂ),
      hw, ?_, ?_, ?_, ?_⟩
    · intro i hne
      by_cases hh : γ i = 0
      · exact hη i (by simpa [hh] using hne)
      exact hγ i hh
    · by_cases hh : w = 1
      · obtain ⟨i,hi,hout'⟩ := hout hh (fun h' ↦ hzero ⟨hh,h'⟩)
        exact .inr ⟨i, by simp [hi], hout'⟩
      exact .inl hh
    · simp only [d,y,Complex.sub_re,Complex.ofReal_re,hc,Nat.cast_add,add_mul,
        Finset.sum_add_distrib]
      ring
    · intro f hf
      have ht := hT.inverse_weight e he k hp f hf
      dsimp only at ht
      rw [hs] at ht
      exact Submodule.mem_sup_left ht

end Langlands.RealCoveringGroups.Bruhat
