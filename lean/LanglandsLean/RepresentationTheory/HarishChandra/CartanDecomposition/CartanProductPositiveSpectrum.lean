import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CartanInvolution
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# The positive spectrum of the original product of Cartan involutions

The original positive Cartan form supplies an inner product solely for
applying the real spectral theorem. The resulting basis and eigenvalues
belong to the original real Lie algebra and its original automorphisms.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- The original product theta1 composed with theta2 admits an original
real eigenbasis with strictly positive eigenvalues.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_positive_eigenbasis_cartanProduct
    {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [FiniteDimensional ℝ L] [LieAlgebra.IsSemisimple ℝ L]
    (θ₁ θ₂ : L ≃ₗ⁅ℝ⁆ L)
    (hθ₁ : IsCartanInvolution θ₁) (hθ₂ : IsCartanInvolution θ₂) :
    ∃ (b : Module.Basis (Fin (Module.finrank ℝ L)) ℝ L)
      («λ» : Fin (Module.finrank ℝ L) → ℝ),
      (∀ i, 0 < «λ» i) ∧ ∀ i, θ₁ (θ₂ (b i)) = «λ» i • b i := by
  let B₁ := cartanForm θ₁
  let B₂ := cartanForm θ₂
  have hs₁ : B₁.IsSymm := cartanForm_isSymm θ₁ hθ₁.1
  have hs₂ : B₂.IsSymm := cartanForm_isSymm θ₂ hθ₂.1
  let core : InnerProductSpace.Core ℝ L := {
    inner := fun X Y ↦ B₁ X Y
    conj_inner_symm := fun X Y ↦ by
      change B₁ Y X = B₁ X Y
      exact hs₁.eq Y X
    re_inner_nonneg := fun X ↦ by
      change 0 ≤ B₁ X X
      by_cases hX : X = 0
      · simp [hX]
      · exact (hθ₁.2 X hX).le
    add_left := fun X Y Z ↦ by simp only [map_add, LinearMap.add_apply]
    smul_left := fun X Y r ↦ by
      change B₁ (r • X) Y = r * B₁ X Y
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    definite := fun X hX ↦ by
      by_contra hne
      exact (hθ₁.2 X hne).ne' hX }
  let : InnerProductSpace.Core ℝ L := core
  let : NormedAddCommGroup L := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let : InnerProductSpace ℝ L := InnerProductSpace.ofCore inferInstance
  let T := θ₂.trans θ₁
  have hpair (X Y : L) : B₁ X (T Y) = B₂ X Y := by
    change -killingForm ℝ L X (θ₁ (θ₁ (θ₂ Y))) =
      -killingForm ℝ L X (θ₂ Y)
    rw [hθ₁.1]
  have hT : T.toLinearMap.IsSymmetric := by
    intro X Y
    change B₁ (T X) Y = B₁ X (T Y)
    calc
      B₁ (T X) Y = B₁ Y (T X) := hs₁.eq _ _
      _ = B₂ Y X := hpair Y X
      _ = B₂ X Y := hs₂.eq _ _
      _ = B₁ X (T Y) := (hpair X Y).symm
  let b := (hT.eigenvectorBasis rfl).toBasis
  let «λ» := hT.eigenvalues rfl
  have heig (i : Fin (Module.finrank ℝ L)) : T (b i) = «λ» i • b i :=
    hT.apply_eigenvectorBasis rfl i
  have hpos (i : Fin (Module.finrank ℝ L)) : 0 < «λ» i := by
    have hne : b i ≠ 0 := b.ne_zero i
    have hp₁ : 0 < B₁ (b i) (b i) := hθ₁.2 (b i) hne
    have hp₂ : 0 < B₂ (b i) (b i) := hθ₂.2 (b i) hne
    have hscale : B₂ (b i) (b i) = «λ» i * B₁ (b i) (b i) := by
      rw [← hpair, heig, map_smul]
      rfl
    rw [hscale] at hp₂
    exact (mul_pos_iff_of_pos_right hp₁).mp hp₂
  exact ⟨b, «λ», hpos, heig⟩

end Langlands.RealCoveringGroups
