import LanglandsLean.RepresentationTheory.HarishChandra.Families.AffineInduction
import Mathlib.RingTheory.Finiteness.Lattice

/-! # Finite spans of individual words on a spectral line -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K p l g V E : Type*} [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
  {P : HarishChandraPair K g} {ρ : Representation ℂ K V}
  (j : p →ₗ⁅ℂ⁆ g) (r : p →ₗ⁅ℂ⁆ l) (ν : ℂ → LieCharacter ℂ l)
  (d : l →ₗ⁅ℂ⁆ Module.End ℂ E) (σ : ℂ → g →ₗ⁅ℂ⁆ Module.End ℂ V)
  (hσ : ∀ z, IsGKModule P ρ (σ z)) (hs : ∀ X, ∃ Y Z, X = j Y + P.embedding Z)
  (q : V →ₗ[ℂ] E) (hi : ∀ v, (∀ k, q (ρ k v) = 0) → v = 0)
  (hq : ∀ z Y v, q (σ z (j Y) v) = action r (ν z) d Y (q v))
  (hν : ∀ Y, ∃ a : Module.Dual ℂ ℂ, ∀ z, ν z Y - ν 0 Y = a z)

include hσ hs hi hq hν

/-- For a fixed word and vector the family of images lies in one
finite-dimensional subspace, even for an infinite-dimensional Levi module.

Blueprint: harish_chandra.line_action
-/
theorem finite_line_action (w : FreeMonoid (K ⊕ g)) (v : V) :
    ∃ U : Submodule ℂ V, Module.Finite ℂ U ∧ ∀ z, joint ρ (σ z) w v ∈ U := by
  induction w using FreeMonoid.inductionOn' with
  | one =>
    refine ⟨Submodule.span ℂ {v}, inferInstance, fun z ↦ ?_⟩
    rw [map_one, Module.End.one_apply]
    exact Submodule.subset_span (Set.mem_singleton _)
  | of_mul a w ih =>
    obtain ⟨U, hU, hu⟩ := ih
    simp only [map_mul, Module.End.mul_apply]
    cases a with
    | inl k =>
      exact ⟨U.map (ρ k), inferInstance, fun z ↦ ⟨_, hu z, rfl⟩⟩
    | inr X =>
      refine ⟨U.map (σ 0 X) ⊔ U.map (σ 1 X), inferInstance, fun z ↦ ?_⟩
      let y := joint ρ (σ z) w v
      change σ z X y ∈ _
      obtain ⟨L, hL⟩ := affine_induction j r ν d σ hσ hs q hi hq hν X y
      have he : σ z X y = σ 0 X y + z • (σ 1 X y - σ 0 X y) := by
        rw [← sub_eq_iff_eq_add', hL z, hL 1, ← map_smul, smul_eq_mul, mul_one]
      rw [he]
      have h₀ : σ 0 X y ∈ U.map (σ 0 X) ⊔ U.map (σ 1 X) :=
        Submodule.mem_sup_left (show σ 0 X y ∈ U.map (σ 0 X) from ⟨_, hu z, rfl⟩)
      have h₁ : σ 1 X y ∈ U.map (σ 0 X) ⊔ U.map (σ 1 X) :=
        Submodule.mem_sup_right (show σ 1 X y ∈ U.map (σ 1 X) from ⟨_, hu z, rfl⟩)
      exact Submodule.add_mem _ h₀ (Submodule.smul_mem _ z (Submodule.sub_mem _ h₁ h₀))

end Langlands.HarishChandra.Parabolic
