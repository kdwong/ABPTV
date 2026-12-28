import LanglandsLean.RepresentationTheory.HarishChandra.Filtrations.ArtinRees
import LanglandsLean.RepresentationTheory.HarishChandra.Finiteness.LieGeneration
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Projection

/-! # Finite orders and a normalization for relative forms -/

noncomputable section

open Module Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {U L S : Submodule ℂ V}

/-- A form on the subspace may be extended to vanish on a given
power and a prescribed complement.

Blueprint: harish_chandra.normalize_extension
-/
theorem extend_normalized (hS : Disjoint (U ⊔ L) S) (f : Dual ℂ V)
    (hf : ∀ v ∈ U, v ∈ L → f v = 0) :
    ∃ g : Dual ℂ V, (∀ v ∈ U, g v = f v) ∧ (∀ v ∈ L, g v = 0) ∧ ∀ v ∈ S, g v = 0 := by
  have hx : f ∈ (U ⊓ (L ⊔ S)).dualAnnihilator := by
    apply (Submodule.mem_dualAnnihilator _).mpr
    intro v hv
    obtain ⟨w,hw,s,hs,he⟩ := Submodule.mem_sup.mp hv.2
    have he' : s = v - w := eq_sub_of_add_eq ((add_comm _ _).trans he)
    have hz : s = 0 := Submodule.disjoint_def.mp hS _ (he'.symm ▸
      (U ⊔ L).sub_mem (Submodule.mem_sup_left hv.1) (Submodule.mem_sup_right hw)) hs
    rw [hz,add_zero] at he
    exact hf v hv.1 (he ▸ hw)
  rw [Subspace.dualAnnihilator_inf_eq] at hx
  obtain ⟨a,ha,g,hg,hag⟩ := Submodule.mem_sup.mp hx
  have h₀ := (Submodule.mem_dualAnnihilator _).mp hg
  refine ⟨g,fun v hv ↦ ?_,fun v hv ↦ h₀ v (Submodule.mem_sup_left hv),
    fun v hv ↦ h₀ v (Submodule.mem_sup_right hv)⟩
  rw [← hag,LinearMap.add_apply,(Submodule.mem_dualAnnihilator _).mp ha v hv,zero_add]

/-- Any finite-codimensional subspace has a finite-dimensional complement.

Blueprint: harish_chandra.normalize_extension
-/
theorem finite_complement (U : Submodule ℂ V) [Module.Finite ℂ (V ⧸ U)] :
    ∃ S : Submodule ℂ V, Module.Finite ℂ S ∧ IsCompl U S := by
  obtain ⟨S,hs⟩ := exists_isCompl U
  exact ⟨S,Module.Finite.of_surjective (Submodule.quotientEquivOfIsCompl U S hs).toLinearMap
    (Submodule.quotientEquivOfIsCompl U S hs).surjective,hs⟩

variable {u : Type*} [LieRing u] [LieAlgebra ℂ u] [Module.Finite ℂ u] [LieModule.IsNilpotent u u]

/-- A single order works for every ordinary relative form at the given parameter.

Blueprint: harish_chandra.normalize_extension
-/
theorem relative_order (σ : u →ₗ⁅ℂ⁆ End ℂ V)
    (hg : IsFinitelyGeneratedLieAction σ) (hσ : ∀ Y, U ≤ U.comap (σ Y)) :
    ∃ j : ℕ, ∀ f : Dual ℂ V, (∀ Y, ∀ v ∈ U, f (σ Y v) = 0) →
      ∀ v ∈ U, v ∈ power (Set.range σ) (j+1) → f v = 0 := by
  let L := ⨆ X, U.map (σ X)
  have hL : L ≤ U := iSup_le fun Y ↦ Submodule.map_le_iff_le_comap.mpr (hσ Y)
  let W := fun n : ℕ ↦ if n = 0 then U else L
  have hw : Antitone W := antitone_nat_of_succ_le fun n ↦ by
    unfold W
    rw [if_neg (Nat.succ_ne_zero n)]
    split
    · exact hL
    · exact le_rfl
  have hi (n Y) : W n ≤ (W (n+1)).comap (σ Y) := by
    apply Submodule.map_le_iff_le_comap.mp
    have h₀ : W n ≤ U := hw (Nat.zero_le _)
    rw [show W (n+1) = L from if_neg (Nat.succ_ne_zero _)]
    exact (Submodule.map_mono h₀).trans (le_iSup (fun X ↦ U.map (σ X)) Y)
  obtain ⟨s,hs,hs'⟩ := (lie_generation_iff σ).mp hg
  obtain ⟨j,hj⟩ := artin_rees W σ hs hs' hw hi
  refine ⟨j,fun f hf v hv h ↦ ?_⟩
  have hl : L ≤ LinearMap.ker f := by
    refine iSup_le fun X ↦ ?_
    rintro _ ⟨w,hw,rfl⟩
    exact hf X w hw
  rw [add_comm] at h
  exact hl (hj 1 ⟨hv,h⟩)

end Langlands.HarishChandra.Jacquet
