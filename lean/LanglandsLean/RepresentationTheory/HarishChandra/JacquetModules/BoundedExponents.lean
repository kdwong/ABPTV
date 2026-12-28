import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetPower
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.Hom

/-! # Uniform bounds on ordinary exponents -/

noncomputable section

open Module Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g u V W : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- The sum of the images of a subspace under a set of operators.

Blueprint: harish_chandra.bounded_exponents
-/
def act (N : Set (End ℂ V)) (U : Submodule ℂ V) := ⨆ Y : N, U.map Y.val

/-- Applying the action once raises the filtration degree.

Blueprint: harish_chandra.bounded_exponents
-/
theorem act_power (N : Set (End ℂ V)) (j : ℕ) : act N (power N j) = power N (j+1) := rfl

/-- All eigenforms on first coinvariants of submodules have real parts
in a fixed interval. The functional is extended arbitrarily off the submodule.

Blueprint: harish_chandra.bounded_exponents
-/
def HasBoundedExponents (ρ : Representation ℂ K V) (σ : g →ₗ⁅ℂ⁆ End ℂ V)
    (i : u →ₗ⁅ℂ⁆ g) (H : g) (b c : ℝ) : Prop :=
  ∀ (U : Subrepresentation (joint ρ σ)) (f : Dual ℂ V) (η : ℂ),
    (∃ v ∈ U, f v ≠ 0) → (∀ Y, ∀ v ∈ U, f (σ (i Y) v) = 0) →
    (∀ v ∈ U, f (σ H v) = η • f v) → b ≤ η.re ∧ η.re ≤ c

variable {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ End ℂ V} {i : u →ₗ⁅ℂ⁆ g} {H : g} {b c : ℝ}
  {τ : Representation ℂ K W} {δ : g →ₗ⁅ℂ⁆ End ℂ W}

/-- Pullback of eigenforms transfers the bounds to every quotient.

Blueprint: harish_chandra.bounded_exponents
-/
theorem HasBoundedExponents.quotient (h : HasBoundedExponents ρ σ i H b c)
    (q : Hom ρ σ τ δ) (hq : Function.Surjective q) : HasBoundedExponents τ δ i H b c := by
  rintro U f η ⟨w,hw,hw'⟩ hf he
  obtain ⟨v,rfl⟩ := hq w
  let L : Subrepresentation (joint ρ σ) :=
    ⟨U.toSubmodule.comap q.toLinearMap,fun m v hv ↦ by
      change q (joint ρ σ m v) ∈ U
      rw [q.isIntertwining]
      exact U.apply_mem_toSubmodule m hv⟩
  refine h L (f.comp q.toLinearMap) η ⟨v,hw,hw'⟩ (fun Y x hx ↦ ?_) (fun x hx ↦ ?_)
  · change f (q (σ (i Y) x)) = 0
    rw [Hom.lie]
    exact hf _ _ hx
  change f (q (σ H x)) = η • f (q x)
  rw [Hom.lie]
  exact he _ hx

end Langlands.HarishChandra.Jacquet
