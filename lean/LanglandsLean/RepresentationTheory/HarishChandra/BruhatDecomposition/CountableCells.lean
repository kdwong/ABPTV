import LanglandsLean.RepresentationTheory.HarishChandra.BruhatDecomposition.CellFiltration
import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.CountableTorsion
import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.CountableAnnihilator

/-! # Finiteness from countably many localized cell terms -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module

namespace Langlands.RealCoveringGroups.Bruhat

open HarishChandra.Jacquet

universe u

variable {ι X Y E D : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup D] [Module ℂ D]
  (P : RootPairing ι ℝ X Y) (b : P.Base) (J : Set ι)
  (m : ι → ℝ) (ξ ρM : X) (x : Dual ℝ X)
  (H : Dual ℝ X → End ℂ E) (N : Set (End ℂ E)) (A : End ℂ D)

/-- The cell filtration with a countable family of localized terms
in each successive quotient.

Blueprint: unitary_shimura.countable_cells
-/
def HasCountableCellFiltration (N₀ : Set (End ℂ D)) (U₀ : Submodule ℂ D) : Prop :=
  ∃ (F : ℕ → Submodule ℂ (Dual ℂ D)) (s : ℕ),
    torsion N₀ ≤ F s ∧ F 0 = ⊥ ∧
    (∀ i ≤ s, ∀ f ∈ F i, (-A.dualMap) f ∈ F i) ∧
    ∀ i < s, F i ≤ F (i+1) ∧
      ∃ T : Set (Dual ℂ E →ₗ[ℂ] Dual ℂ D), T.Countable ∧
        (∀ j ∈ T, IsCellTerm.{u} P b J m ξ ρM x H N A (F i) U₀ j) ∧
        F (i+1) ≤ F i ⊔ ⨆ j : T, (torsion N).map j.val

variable {P b J m ξ ρM x H N A} {N₀ : Set (End ℂ D)} {U₀ : Submodule ℂ D}

/-- Forgetting the countable sets gives the localized filtration.

Blueprint: unitary_shimura.countable_cells
-/
theorem HasCountableCellFiltration.filtration
    (h : HasCountableCellFiltration.{u} P b J m ξ ρM x H N A N₀ U₀) :
    HasCellFiltration.{u} P b J m ξ ρM x H N A N₀ U₀ := by
  obtain ⟨F,s,hs,h₀,hf,hstep⟩ := h
  refine ⟨F,s,hs,h₀,hf,fun i hi ↦ ?_⟩
  obtain ⟨hm,T,_,ht,he⟩ := hstep i hi
  refine ⟨hm,he.trans (sup_le_sup le_rfl ?_)⟩
  exact iSup_le fun j ↦ le_iSup (fun j : {j // IsCellTerm.{u} P b J m ξ ρM x H N A (F i) U₀ j} ↦
    (torsion N).map j.val) ⟨j.val,ht _ j.property⟩

/-- Countable dimension of the full torsion dual forces the first
ordinary quotient of the ambient module to be finite dimensional.

Blueprint: unitary_shimura.countable_cells
-/
theorem HasCountableCellFiltration.finite
    (h : HasCountableCellFiltration.{u} P b J m ξ ρM x H N A N₀ U₀)
    [Module.Finite ℂ (Submodule.span ℂ N)] [Module.Finite ℂ (E ⧸ power N 1)] :
    Module.Finite ℂ (D ⧸ power N₀ 1) := by
  obtain ⟨F,s,hs,h₀,_,hstep⟩ := h
  obtain ⟨S,hS,hf⟩ := countable_filtration _ (countable_torsion N) F s h₀ (by
    intro i hi
    obtain ⟨_,T,hT,_,ht⟩ := hstep i hi
    exact ⟨T,hT,ht⟩)
  exact HarishChandra.finite_of_countable_annihilator _ hS
    ((show (power N₀ 1).dualAnnihilator ≤ torsion N₀ from
      fun f hh ↦ ⟨1,(Submodule.mem_dualAnnihilator f).mp hh⟩).trans (hs.trans hf))

end Langlands.RealCoveringGroups.Bruhat
