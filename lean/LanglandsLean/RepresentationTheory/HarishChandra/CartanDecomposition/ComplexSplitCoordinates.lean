import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RestrictedSimpleExpansion
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Linearity in the real and imaginary split directions -/

noncomputable section

open RootPairing TauCeti Module

namespace Langlands.RealCoveringGroups.StandardIntegral

variable {η T X : Type*} [Finite η]
  [AddCommGroup T] [Module ℂ T] [AddCommGroup X] [Module ℝ X]
  {Φ : RootPairing η ℂ (Dual ℂ T) T} [Φ.IsRootSystem] [Φ.IsCrystallographic]

/-- It suffices to identify the complex simple roots on all split coordinates.

Blueprint: unitary_shimura.complex_split_coordinates
-/
theorem complex_split_coordinates (B : Φ.Base)
    (Z : Dual ℝ X × Dual ℝ X → T)
    (h : ∀ k ∈ B.support, ∃ v : X, ∀ y, Φ.root k (Z y) = splitValue y v) :
    (∀ y z, Z (y-z,0) = Z (y,0) - Z (z,0)) ∧
    (∀ (r : ℝ) y, Z (r • y,0) = (r : ℂ) • Z (y,0)) ∧
    (∀ y z, Z (y,z) = Z (y,0) + Complex.I • Z (z,0)) ∧
    ∀ y (k : η), ∃ r : ℝ, Φ.root k (Z (y,0)) = (r : ℂ) := by
  have he (t u : T) (he : ∀ k ∈ B.support, Φ.root k t = Φ.root k u) : t = u := by
    have h₁ : Dual.eval ℂ T t = Dual.eval ℂ T u := by
      apply B.toWeightBasis.ext
      intro i
      rw [B.toWeightBasis_apply]
      exact he _ i.property
    exact (Module.Free.chooseBasis ℂ T).eval_injective h₁
  refine ⟨fun y z ↦ he _ _ ?_,fun r y ↦ he _ _ ?_,fun y z ↦ he _ _ ?_,fun y ↦ ?_⟩
  · intro k hk
    obtain ⟨v,hv⟩ := h k hk
    simp only [map_sub,hv,splitValue_real,LinearMap.sub_apply,Complex.ofReal_sub]
  · intro k hk
    obtain ⟨v,hv⟩ := h k hk
    simp only [map_smul,hv,splitValue_real,LinearMap.smul_apply,smul_eq_mul,Complex.ofReal_mul]
  · intro k hk
    obtain ⟨v,hv⟩ := h k hk
    rw [map_add,map_smul,hv,hv,hv,splitValue_real,splitValue_real]
    rfl
  refine real_root_values B _ ?_
  intro k hk
  obtain ⟨v,hv⟩ := h k hk
  exact ⟨y v,(hv _).trans (splitValue_real _ _)⟩

end Langlands.RealCoveringGroups.StandardIntegral
