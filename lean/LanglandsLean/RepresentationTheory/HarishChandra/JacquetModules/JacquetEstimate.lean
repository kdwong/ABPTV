import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetPower
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetPolynomial

/-! # The ordinary exponent estimate and its transport -/

noncomputable section

open Module Polynomial

namespace Langlands.HarishChandra.Jacquet

variable {g V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- A common annihilator away from the lower ray, modulo the first power.

Blueprint: harish_chandra.jacquet_estimate
-/
def ExcludesRay (A : End ℂ V) (N : Set (End ℂ V)) (χ : ℂ) (U : Submodule ℂ V) : Prop :=
  ∃ b : Polynomial ℂ, (∀ t : ℝ, 0 ≤ t → b.eval (χ - t) ≠ 0) ∧
    ∀ v ∈ U, aeval A b v ∈ power N 1

variable {σ : g → End ℂ V} {τ : g → End ℂ W} {R : Set g} {T : V →ₗ[ℂ] W}

/-- Morphisms preserve the nilradical filtration.

Blueprint: harish_chandra.jacquet_estimate
-/
theorem map_power (h : ∀ X v, T (σ X v) = τ X (T v)) (n : ℕ) :
    power (σ '' R) n ≤ (power (τ '' R) n).comap T := by
  induction n with
  | zero => rw [power, power]; exact fun _ _ ↦ Submodule.mem_top
  | succ n ih =>
    apply power_le
    rintro _ ⟨Y,hY,rfl⟩ v hv
    change T (σ Y v) ∈ power (τ '' R) (n+1)
    rw [h]
    exact apply_mem (Set.mem_image_of_mem τ hY) (ih hv)

/-- The same polynomial bounds exponents on a quotient or an isomorphic copy.

Blueprint: harish_chandra.jacquet_estimate
-/
theorem ExcludesRay.map {a : g} {χ : ℂ} {U : Submodule ℂ V} {U' : Submodule ℂ W}
    (hb : ExcludesRay (σ a) (σ '' R) χ U)
    (h : ∀ X v, T (σ X v) = τ X (T v)) (hu : U' ≤ U.map T) :
    ExcludesRay (τ a) (τ '' R) χ U' := by
  obtain ⟨b,hn,hb⟩ := hb
  refine ⟨b, hn, fun v hv ↦ ?_⟩
  obtain ⟨w,hw,rfl⟩ := hu hv
  rw [← polynomial_intertwine (h a)]
  exact map_power h 1 (hb w hw)

end Langlands.HarishChandra.Jacquet
