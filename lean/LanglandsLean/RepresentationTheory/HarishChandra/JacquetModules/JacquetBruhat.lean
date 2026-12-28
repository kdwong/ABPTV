import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetTorsion
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetTests

/-! # The ordinary exponent estimate from a filtration of the minimal Jacquet module -/

noncomputable section

open Module Polynomial

namespace Langlands.HarishChandra.Jacquet

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {A : End ℂ V} {N M : Set (End ℂ V)} {U : Submodule ℂ V} {χ : ℂ}

/-- Pass from the weights of the minimal Jacquet module in the full
dual to the ordinary coinvariants for a larger parabolic.

Blueprint: harish_chandra.jacquet_bruhat
-/
theorem excludesRay_of_bruhat (hU : ∀ v ∈ U, A v ∈ U)
    (hN : ∀ v ∈ power N 1, A v ∈ power N 1)
    (ha : ∃ b : Polynomial ℂ, b ≠ 0 ∧ ∀ v ∈ U, aeval A b v ∈ power N 1)
    (hs : ∀ Y ∈ M, ∀ v ∈ power N 1, Y v ∈ power N 1)
    (hsep : ∀ v, (∀ k, v ∈ power N 1 ⊔ power M k) → v ∈ power N 1)
    (F : ℕ → Submodule ℂ (Dual ℂ V)) (s : ℕ) (hF : torsion (N ∪ M) ≤ F s)
    (h0 : ∀ f ∈ F 0, ∀ v ∈ U, f v = 0)
    (hstep : ∀ i < s, F (i+1) ≤ Submodule.span ℂ {f | ∃ μ : ℂ, μ.re < -χ.re ∧
      ∃ m : ℕ, ((-A.dualMap - μ • (1 : End ℂ (Dual ℂ V))) ^ m) f ∈ F i}) :
    ExcludesRay A N χ U :=
  excludesRay_of_tests hU hN ha (torsion (N ∪ M) : Set _)
    (fun v _ ↦ torsion_separates hs hsep v)
    (fun _ hf ↦ testSpace_filtration hU F s h0 hstep (hF hf))

end Langlands.HarishChandra.Jacquet
