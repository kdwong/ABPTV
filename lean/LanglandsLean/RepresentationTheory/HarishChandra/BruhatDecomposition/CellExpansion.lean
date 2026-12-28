import LanglandsLean.RepresentationTheory.HarishChandra.BruhatDecomposition.CellShift

/-! # The Bruhat expansion from localized cells -/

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

/-- Enlarge every filtration space by the annihilator of the
evaluation kernel. All remaining terms are shifted Levi maps.

Blueprint: unitary_shimura.cell_expansion
-/
theorem HasCellFiltration.expansion {N₀ : Set (End ℂ D)}
    (h : HasCellFiltration P b J m ξ ρM x H N A N₀ U₀)
    (hA : ∀ v ∈ U₀, A v ∈ U₀) :
    HasBruhatExpansion P b J m ξ ρM x H N A N₀ U₀ := by
  obtain ⟨F,s,hs,h₀,hf,hstep⟩ := h
  refine ⟨fun i ↦ F i ⊔ U₀.dualAnnihilator,s,hs.trans le_sup_left,?_,?_,?_⟩
  · dsimp only
    simp only [h₀,bot_sup_eq]
    exact fun f h ↦ (Submodule.mem_dualAnnihilator f).mp h
  · intro i hi f h
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp h
    rw [map_add]
    refine Submodule.add_mem_sup (hf i hi _ ha) ?_
    refine (Submodule.mem_dualAnnihilator _).mpr fun v hv ↦ ?_
    change -b (A v) = 0
    rw [(Submodule.mem_dualAnnihilator b).mp hb (A v) (hA v hv),neg_zero]
  · intro i hi
    obtain ⟨hm,hl⟩ := hstep i hi
    refine ⟨sup_le_sup hm le_rfl, sup_le (hl.trans (sup_le
      (le_sup_left.trans le_sup_left) ?_)) (le_sup_right.trans le_sup_left)⟩
    refine iSup_le fun j ↦ ?_
    rcases j.property.shift with hj|hj
    · exact hj.trans le_sup_left
    exact le_sup_of_le_right (le_iSup (fun z : {z //
      IsShiftedLeviMap P b J m ξ ρM x H N A (F i ⊔ U₀.dualAnnihilator) z} ↦
        (torsion N).map z.val) ⟨j.val,hj⟩)

end Langlands.RealCoveringGroups.Bruhat
