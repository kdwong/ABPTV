import LanglandsLean.RepresentationTheory.HarishChandra.BruhatDecomposition.CellFiltration

/-! # Minimal coinvariants and localized cells -/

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

/-- Nonvanishing on the induced module forces nonvanishing on
the inducing module, by the spanning property of the cells.

Blueprint: unitary_shimura.cell_nonvanishing
-/
theorem HasCellFiltration.nonzero_inducing {N₀ : Set (End ℂ D)}
    (h : HasCellFiltration P b J m ξ ρM x H N A N₀ U₀)
    (hd : power N₀ 1 ≠ ⊤) : power N 1 ≠ ⊤ := by
  intro he
  have hp (j : ℕ) : power N j = ⊤ := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [power,ih]
      exact he
  have hz : torsion N = ⊥ := by
    refine bot_unique fun f hf ↦ ?_
    obtain ⟨j,hj⟩ := mem_torsion.mp hf
    rw [hp] at hj
    exact LinearMap.ext fun v ↦ hj v Submodule.mem_top
  obtain ⟨F,s,hs,h₀,_,hstep⟩ := h
  have hf (j : ℕ) (hj : j ≤ s) : F j = ⊥ := by
    induction j with
    | zero => exact h₀
    | succ j ih =>
      have hh := (hstep j hj).2
      rw [ih (Nat.le_of_succ_le hj)] at hh
      exact bot_unique (hh.trans (sup_le le_rfl (iSup_le fun k ↦ by rw [hz,Submodule.map_bot])))
  rw [hf s le_rfl] at hs
  apply hd
  rw [← Submodule.dualAnnihilator_eq_bot_iff]
  exact bot_unique ((show (power N₀ 1).dualAnnihilator ≤ torsion N₀ from
    fun f hh ↦ ⟨1,(Submodule.mem_dualAnnihilator f).mp hh⟩).trans hs)

end Langlands.RealCoveringGroups.Bruhat
