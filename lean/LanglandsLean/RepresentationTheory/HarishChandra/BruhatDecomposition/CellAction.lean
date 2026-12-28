import LanglandsLean.RepresentationTheory.HarishChandra.BruhatDecomposition.BruhatExpansion

/-! # The diagonal action on tensor factors for a Bruhat cell -/

noncomputable section

open scoped Classical
open Module

namespace Langlands.RealCoveringGroups.Bruhat

variable {S : Type*} [Fintype S] {R : S → Type*} [∀ i, Ring (R i)] [∀ i, Algebra ℂ (R i)]
  {U : Type*} [Ring U] [Algebra ℂ U]
  {F V : Type*} [AddCommGroup F] [Module ℂ F] [AddCommGroup V] [Module ℂ V]

/-- The infinitesimal tensor product rule modulo a preceding filtration
space. The localized factors need not lie in a common algebra.

Blueprint: unitary_shimura.cell_action
-/
def IsCellMap (B : End ℂ V) (C : End ℂ F) (T : Submodule ℂ F) (L : Submodule ℂ V)
    (c : ℂ) (H : ∀ i, R i) (h : U) (J : MultilinearMap ℂ R (U →ₗ[ℂ] F →ₗ[ℂ] V)) : Prop :=
  ∀ z u, ∀ f ∈ T, B (J z u f) - J z u (C f) - c • J z u f -
    J z (h * u - u * h) f -
    ∑ i, J (Function.update z i (H i * z i - z i * H i)) u f ∈ L

end Langlands.RealCoveringGroups.Bruhat
