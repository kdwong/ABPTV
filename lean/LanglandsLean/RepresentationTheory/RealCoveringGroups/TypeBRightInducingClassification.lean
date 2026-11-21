import LanglandsLean.RepresentationTheory.RealCoveringGroups.NegativeCoordinateCliffordRealizations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBRightSpinExhaustion
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBRightHalfSpinExhaustion

/-! The spin and half-spin classification of all genuine right Cartan types. -/

noncomputable section

open CliffordAlgebra Matrix Module RealCoveringGroup Representation
open Langlands.ClassicalAndExceptionalGroups

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

variable {J : Type} {L X : Type*} [Fintype J] [LinearOrder J] [Group L]
  [AddCommGroup X] [Module ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X]

local notation "w" => fun _ : J ↦ (-1 : ℝ)
local notation "Q꜀" => QuadraticMap.weightedSumSquares ℂ (fun j ↦ (w j : ℂ))
local notation "b꜀" => Pi.basisFun ℂ J
local notation "D" => (diagonalSignsToSpecialOrthogonal (ι := J)).range
local notation "S" => ExteriorAlgebra ℂ (Fin (Fintype.card J / 2) → ℂ)

private theorem realNegativeOne_complex : ((-1 : ℝ) : ℂ) = (-1 : ℂ) := by norm_num

/-- The explicit spin endomorphism identification for the original negative coordinate form. -/
def typeBRightOddCliffordExteriorEquiv (ho : Odd (Fintype.card J)) :
    CliffordAlgebra.even Q꜀ ≃ₐ[ℂ] Module.End ℂ S := by
  have hQ : Q꜀ = QuadraticMap.weightedSumSquares ℂ (fun _ : J ↦ (-1 : ℂ)) := by
    congr 1
    funext j
    exact realNegativeOne_complex
  rw [hQ]
  exact negativeOddCoordinateEvenCliffordExteriorEquiv (J := J) ho

/-- The explicit full spin endomorphism identification in even dimension. -/
def typeBRightEvenCliffordExteriorEquiv (he : Even (Fintype.card J)) :
    CliffordAlgebra Q꜀ ≃ₐ[ℂ] Module.End ℂ S := by
  have hQ : Q꜀ = QuadraticMap.weightedSumSquares ℂ (fun _ : J ↦ (-1 : ℂ)) := by
    congr 1
    funext j
    exact realNegativeOne_complex
  rw [hQ]
  exact negativeEvenCoordinateCliffordExteriorEquiv (J := J) he

variable (C : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup J ℝ) L)
  (e : L ≃* spinGroup (QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ))))
  (hz : (e C.z : CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ)))) = -1)
  (hp : ∀ g, (C.proj g).val = LinearMap.toMatrixAlgEquiv'
    (spinVectorAction (QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ)))
      (e g) : Module.End ℝ (J → ℝ)))

local notation "Γ" => C.preimage D

include hz hp in
/-- In odd dimension every genuine irreducible right Cartan type is
the restriction of the explicit spin representation. -/
theorem typeBRightCartan_genuine_irreducible_equiv_spin
    (ho : Odd (Fintype.card J)) (δ : Representation ℂ Γ X) [IsIrreducible δ]
    (hg : (preimageCover C D).IsGenuine δ) :
    Nonempty (Representation.Equiv δ
      (((typeBRightOddCliffordExteriorEquiv (J := J) ho).toAlgHom.toMonoidHom.comp
        (typeBRightComplexCliffordHom e)).comp (Γ).subtype)) := by
  have hComplex (i j : J) (hij : i ≠ j) : (Q꜀).IsOrtho (b꜀ i) (b꜀ j) := by
    simpa only [realNegativeOne_complex] using
      negativeComplexCoordinate_ortho i j hij
  obtain ⟨T, hT, ⟨E⟩⟩ := typeBRightCartan_equiv_spin_of_evenCliffordEquiv C e hz hp
    hComplex (typeBRightOddCliffordExteriorEquiv (J := J) ho) δ hg
  rw [← hT]
  exact ⟨Representation.Equiv.mk E.toLinearEquiv
    (fun g ↦ E.toIntertwiningMap.isIntertwining' g.val)⟩

include hz hp in
/-- In positive even dimension every genuine irreducible right Cartan
type is the restriction of one of the two explicit half-spin representations. -/
theorem typeBRightCartan_genuine_irreducible_equiv_halfSpin [Nonempty J]
    (he : Even (Fintype.card J)) (δ : Representation ℂ Γ X) [IsIrreducible δ]
    (hg : (preimageCover C D).IsGenuine δ) :
    ∃ ε : ℂ, ε * ε = 1 ∧ Nonempty (Representation.Equiv δ
      (((evenCliffordVolumeAction Q꜀ b꜀ (by
          intro i j hij
          simpa only [realNegativeOne_complex] using
            negativeComplexCoordinate_ortho i j hij)
          (typeBRightEvenCliffordExteriorEquiv (J := J) he) ε).toMonoidHom.comp
        (typeBRightComplexCliffordHom e)).comp (Γ).subtype)) := by
  have hComplex (i j : J) (hij : i ≠ j) : (Q꜀).IsOrtho (b꜀ i) (b꜀ j) := by
    simpa only [realNegativeOne_complex] using
      negativeComplexCoordinate_ortho i j hij
  have hnorm (i : J) : Q꜀ (b꜀ i) = -1 := by
    simpa only [realNegativeOne_complex] using negativeComplexCoordinate_sq i
  obtain ⟨T, hT, ε, hε, ⟨E⟩⟩ := typeBRightCartan_equiv_halfSpin_of_cliffordEquiv C e hz hp
    hComplex he (typeBRightEvenCliffordExteriorEquiv (J := J) he)
    (normalizedCoordinateCliffordVolume_sq Q꜀ b꜀ hComplex hnorm) δ hg
  refine ⟨ε, hε, ?_⟩
  rw [← hT]
  exact ⟨Representation.Equiv.mk E.toLinearEquiv
    (fun g ↦ E.toIntertwiningMap.isIntertwining' g.val)⟩

end Langlands.RealCoveringGroups
