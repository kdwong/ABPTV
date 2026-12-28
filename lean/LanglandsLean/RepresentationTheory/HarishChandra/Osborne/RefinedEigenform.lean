import LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.ExtremeEigenvector
import LanglandsLean.RepresentationTheory.HarishChandra.Osborne.TriangularRefinement

/-! # An ordinary exponent on an extremal functional -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Osborne

open Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g u n : Type*} [LieRing g] [LieAlgebra ℂ g] [LieRing u] [LieAlgebra ℂ u]
  [LieRing n] [LieAlgebra ℂ n]
  {i : u →ₗ⁅ℂ⁆ g} {H Δ : g} {S : Set g} {j : n →ₗ⁅ℂ⁆ g}
  (hr : IsRefinement i H Δ S j)
  {V : Type*} [AddCommGroup V] [Module ℂ V] (σ : g →ₗ⁅ℂ⁆ End ℂ V)

include hr in
/-- Refining the split grading preserves the prescribed split exponent.

Blueprint: harish_chandra.refined_eigenform
-/
theorem IsRefinement.eigenform [Module.Finite ℂ (V ⧸ power (Set.range (σ.comp i)) 1)]
    (η : ℂ) (f : Dual ℂ V) (hf : f ≠ 0) (hu : ∀ Y v, f (σ (i Y) v) = 0)
    (he : ∀ v, f (σ H v) = η • f v) :
    ∃ (a : Dual ℂ V) (χ : ℂ), a ≠ 0 ∧ (∀ Y v, a (σ (i Y) v) = 0) ∧
      (∀ X ∈ S, ∀ v, a (σ X v) = 0) ∧ (∀ v, a (σ H v) = η • a v) ∧
      ∀ v, a (σ Δ v) = χ • a v := by
  let U := power (Set.range (σ.comp i)) 1
  let W := U.dualAnnihilator ⊓ End.eigenspace (σ H).dualMap η
  have : Module.Finite ℂ U.dualAnnihilator := Submodule.finite_dualAnnihilator_iff.mpr inferInstance
  have : Module.Finite ℂ W := Submodule.finiteDimensional_of_le
    (show W ≤ U.dualAnnihilator from inf_le_left)
  have mem (a : Dual ℂ V) : a ∈ W ↔
      (∀ Y v, a (σ (i Y) v) = 0) ∧ ∀ v, a (σ H v) = η • a v := by
    constructor
    · intro ha
      exact ⟨fun Y v ↦ (U.mem_dualAnnihilator _).mp ha.1 _ (apply_mem
        (Set.mem_range_self (f := σ.comp i) Y) (show v ∈ power (Set.range (σ.comp i)) 0
          from Submodule.mem_top)),fun v ↦ LinearMap.congr_fun (End.mem_eigenspace_iff.mp ha.2) v⟩
    rintro ⟨ha,hη⟩
    have hh : U ≤ LinearMap.ker a := by
      refine power_le ?_
      rintro _ ⟨Y,rfl⟩ v _
      exact ha Y v
    exact ⟨(U.mem_dualAnnihilator _).mpr fun _ hv ↦ hh hv,
      End.mem_eigenspace_iff.mpr (LinearMap.ext hη)⟩
  have st (X : g) (hn : ∀ Y, ∃ Z, ⁅X,i Y⁆ = i Z) (hs : ∃ Z, ⁅H,X⁆ = i Z) :
      ∀ a ∈ W, (σ X).dualMap a ∈ W := by
    intro a ha
    obtain ⟨ha',hη⟩ := (mem a).mp ha
    have h (Y Z : g) (v : V) : σ Y (σ Z v) - σ Z (σ Y v) = σ ⁅Y,Z⁆ v := by
      rw [σ.map_lie]
      rfl
    refine (mem _).mpr ⟨fun Y v ↦ ?_,fun v ↦ ?_⟩
    · obtain ⟨Z,hZ⟩ := hn Y
      change a (σ X (σ (i Y) v)) = 0
      rw [sub_eq_iff_eq_add.mp (h X (i Y) v),hZ,map_add,ha',ha',add_zero]
    obtain ⟨Z,hZ⟩ := hs
    have hh := congrArg a (h H X v)
    rw [map_sub,hη,hZ,ha',sub_eq_zero] at hh
    exact hh.symm
  obtain ⟨a,χ,ha,h₀,hχ,hm⟩ := extreme_eigenvector (σ Δ).dualMap W
    ⟨f,(mem _).mpr ⟨hu,he⟩,hf⟩ (st Δ hr.normalize
      ⟨0,by rw [← lie_skew,hr.commute,neg_zero,map_zero]⟩)
  obtain ⟨ha',hη⟩ := (mem a).mp ha
  refine ⟨a,χ,h₀,ha',?_,hη,fun v ↦ LinearMap.congr_fun hχ v⟩
  intro X hX v
  obtain ⟨c,hc,hc'⟩ := hr.positive X hX
  refine LinearMap.congr_fun (hm (σ X).dualMap c hc (st X (hr.stable X hX)
    (hr.split X hX)) (fun b ↦ LinearMap.ext fun w ↦ ?_)) v
  change b (σ Δ (σ X w)) - b (σ X (σ Δ w)) = c • b (σ X w)
  have hb := congrArg σ hc'
  rw [σ.map_lie,LieRing.of_associative_ring_bracket,map_smul] at hb
  rw [← map_sub,show σ Δ (σ X w) - σ X (σ Δ w) = c • σ X w from
    LinearMap.congr_fun hb w,map_smul]

end Langlands.HarishChandra.Osborne
