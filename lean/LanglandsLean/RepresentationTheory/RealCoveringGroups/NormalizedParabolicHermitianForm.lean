import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedParabolicInducingAction
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Ring

/-! # The Hermitian pairing of the normalized parabolic differential -/

noncomputable section

open scoped ContDiff Manifold TensorProduct ComplexConjugate

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

local instance normalizedParabolicHermitianRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {P EP HP L EL HL V : Type*}
  [Group P] [TopologicalSpace P] [NormedAddCommGroup EP] [NormedSpace ℝ EP] [CompleteSpace EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [ChartedSpace HP P] [LieGroup IP ∞ P]
  [Group L] [TopologicalSpace L] [NormedAddCommGroup EL] [NormedSpace ℝ EL] [CompleteSpace EL]
  [TopologicalSpace HL] {IL : ModelWithCorners ℝ EL HL} [ChartedSpace HL L] [LieGroup IL ∞ L]

section Sesquilinear

variable [AddCommGroup V] [Module ℂ V]

set_option backward.isDefEq.respectTransparency false in
/-- The normalized differential contributes twice the real part of the
normalizing differential to an infinitesimally invariant sesquilinear
form of the Levi module.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem normalizedParabolicInducingLieAction_sesquilinear_add
    (p : P →* L) (hp : ContMDiff IP IL ∞ p)
    (χ : P →* ℂˣ) (hχ : ContMDiff IP 𝓘(ℝ, ℂ) ∞ χ)
    (σ : (ℂ ⊗[ℝ] GroupLieAlgebra IL L) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hb : ∀ (Y : GroupLieAlgebra IL L) (v w : V),
      b (σ (1 ⊗ₜ[ℝ] Y) v) w + b v (σ (1 ⊗ₜ[ℝ] Y) w) = 0)
    (X : GroupLieAlgebra IP P) (v w : V) :
    b (normalizedParabolicInducingLieAction p hp χ hχ σ (1 ⊗ₜ[ℝ] X) v) w +
      b v (normalizedParabolicInducingLieAction p hp χ hχ σ (1 ⊗ₜ[ℝ] X) w) =
      ((2 * (scalarCharacterLieDifferential χ hχ X).re : ℝ) : ℂ) * b v w := by
  let z := scalarCharacterLieDifferential χ hχ X
  let Y := LieGroups.homLieDifferential (I := IP) (J := IL) p X
  have hz : conj z + z = ((2 * z.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [two_mul]
  simp only [normalizedParabolicInducingLieAction_real_apply, map_add, LinearMap.add_apply,
    map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
  change (b (σ (1 ⊗ₜ[ℝ] Y) v) w + conj z * b v w) +
      (b v (σ (1 ⊗ₜ[ℝ] Y) w) + z * b v w) = _
  rw [← hz]
  calc
    _ = (b (σ (1 ⊗ₜ[ℝ] Y) v) w + b v (σ (1 ⊗ₜ[ℝ] Y) w)) +
        (conj z + z) * b v w := by ring
    _ = _ := by rw [hb, zero_add]

end Sesquilinear

variable [NormedAddCommGroup V] [InnerProductSpace ℂ V]

set_option backward.isDefEq.respectTransparency false in
/-- If the inducing form is invariant under the real Levi differential,
the normalized parabolic differential contributes exactly twice the real
part of the normalizing character differential to the pairing.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem normalizedParabolicInducingLieAction_inner_add
    (p : P →* L) (hp : ContMDiff IP IL ∞ p)
    (χ : P →* ℂˣ) (hχ : ContMDiff IP 𝓘(ℝ, ℂ) ∞ χ)
    (σ : (ℂ ⊗[ℝ] GroupLieAlgebra IL L) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hσ : ∀ (Y : GroupLieAlgebra IL L) (v w : V),
      inner ℂ (σ (1 ⊗ₜ[ℝ] Y) v) w + inner ℂ v (σ (1 ⊗ₜ[ℝ] Y) w) = 0)
    (X : GroupLieAlgebra IP P) (v w : V) :
    inner ℂ (normalizedParabolicInducingLieAction p hp χ hχ σ (1 ⊗ₜ[ℝ] X) v) w +
      inner ℂ v (normalizedParabolicInducingLieAction p hp χ hχ σ (1 ⊗ₜ[ℝ] X) w) =
      ((2 * (scalarCharacterLieDifferential χ hχ X).re : ℝ) : ℂ) * inner ℂ v w := by
  exact normalizedParabolicInducingLieAction_sesquilinear_add p hp χ hχ σ
    (innerₛₗ ℂ) hσ X v w

end Langlands.RealCoveringGroups
