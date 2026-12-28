import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetBounds
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetLowering

/-! # Positive grading directions in a finite-dimensional Lie algebra -/

noncomputable section

open LieAlgebra Module

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g V : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g]
  [AddCommGroup V] [Module ℂ V]
  (σ : g →ₗ⁅ℂ⁆ End ℂ V) {H : g} {R : Set g}
  (hR : ∀ Y ∈ R, ∃ c : ℝ, 0 < c ∧ ⁅H,Y⁆ = (c : ℂ) • Y)

include hR

/-- Finiteness and a uniform positive lower bound come from the
adjoint representation, regardless of the dimension of the module.

Blueprint: harish_chandra.jacquet_positive
-/
theorem positive_weights :
    ∃ (S : Finset ℝ) (ε : ℝ), 0 < ε ∧ (∀ c ∈ S, ε ≤ c) ∧
      ∀ Y ∈ R, ∃ c ∈ S, ⁅H,Y⁆ = (c : ℂ) • Y := by
  classical
  let s := insert (1 : ℝ) ((ad ℂ g H).finite_hasEigenvalue.image Complex.re).toFinset
  let S := s.filter fun c ↦ 0 < c
  have h1 : (1 : ℝ) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, one_pos⟩
  have hs : S.Nonempty := ⟨_, h1⟩
  refine ⟨S, S.min' hs, (Finset.mem_filter.mp (S.min'_mem hs)).2,
    fun c h ↦ S.min'_le c h, fun Y hy ↦ ?_⟩
  by_cases he : Y = 0
  · exact ⟨1,h1, by rw [he, lie_zero, smul_zero]⟩
  obtain ⟨c, hc, h⟩ := hR Y hy
  have hv : (ad ℂ g H).HasEigenvalue (c : ℂ) :=
    End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.mpr h, he⟩
  exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem
    ((((ad ℂ g H).finite_hasEigenvalue.image Complex.re).mem_toFinset).mpr ⟨(c : ℂ), hv, Complex.ofReal_re c⟩), hc⟩, h⟩

/-- The same finite list of weights works in any module.

Blueprint: harish_chandra.jacquet_positive
-/
theorem positive_grading :
    ∃ S : Finset ℝ, (∀ c ∈ S, 0 < c) ∧ ∀ Y ∈ σ '' R, ∃ c ∈ S,
      ∀ v, σ H (Y v) - Y (σ H v) = (c : ℂ) • Y v := by
  obtain ⟨S, ε, hε, hs, hw⟩ := positive_weights hR
  refine ⟨S, fun c hc ↦ lt_of_lt_of_le hε (hs c hc), ?_⟩
  rintro _ ⟨Y, hy, rfl⟩
  obtain ⟨c,hc,h⟩ := hw Y hy
  have he := congrArg σ h
  rw [σ.map_lie, Ring.lie_def, map_smul] at he
  exact ⟨c,hc, fun v ↦ LinearMap.congr_fun he v⟩

/-- The action of H descends to every finite level.

Blueprint: harish_chandra.jacquet_positive
-/
theorem positive_stable (n : ℕ) :
    power (σ '' R) n ≤ (power (σ '' R) n).comap (σ H) := by
  obtain ⟨_, _, hs⟩ := positive_grading σ hR
  exact grading_stable hs n

/-- Opposite root vectors therefore act continuously.

Blueprint: harish_chandra.jacquet_positive
-/
theorem positive_lowering {X : g} {r : ℝ} (hx : ⁅H,X⁆ = (r : ℂ) • X) :
    ∃ d : ℕ, ∀ n, power (σ '' R) (n+d) ≤ (power (σ '' R) n).comap (σ X) := by
  obtain ⟨S, ε, hε, hs, hw⟩ := positive_weights hR
  refine lowering σ hε (H := H) (fun Y hY ↦ ?_) hx
  obtain ⟨c,hc,h⟩ := hw Y hY
  exact ⟨c, hs _ hc, h⟩

end Langlands.HarishChandra.Jacquet
