import LanglandsLean.RepresentationTheory.RealCoveringGroups.WeylOperators
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Matrix.Mul

/-! # Finite Cartan reflection factors -/

noncomputable section

open Module RootPairing Matrix

namespace Langlands.RealCoveringGroups

/-- The normalized operators act by the corresponding Weyl reflection factors
on a common isometrically embedded Cartan multiplicity space. -/
def HasFiniteCartanReflectionFactors
    {Y M ι Index : Type*} [AddCommGroup Y] [Module ℝ Y]
    [AddCommGroup M] [Module ℂ M] [Fintype ι]
    (P : RootPairing ι ℝ (Dual ℝ Y) Y) (c : InnerProductSpace.Core ℂ M)
    (β : Index → ι) (Q : Index → ℂ → Module.End ℂ M) : Prop :=
  ∃ (d : ℕ) (σ : P.weylGroup →* Matrix (Fin d) (Fin d) ℂ)
    (j : Dual ℝ Y →ₗ[ℝ] (Fin d → ℂ)) (J : (Fin d → ℂ) →ₗ[ℂ] M),
    Function.Injective J ∧ Function.Injective j ∧
    (∀ w q, σ w *ᵥ j q = j (w • q)) ∧
    (∀ x y, c.inner (J x) (J y) = star x ⬝ᵥ y) ∧
    ∀ i (s : ℝ), 0 < s → ∀ x,
      Q i (s : ℂ) (J x) = J (normalizedWeylFactor
        (Matrix.toLin' (σ (RootPairing.weylGroup.ofIdx P (β i)))) (s : ℂ) x)

end Langlands.RealCoveringGroups
