import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBRightCartanCliffordSpan

/-! The unique complex even Clifford action of a genuine right Cartan type. -/

noncomputable section

open CliffordAlgebra Matrix Module RealCoveringGroup Representation
open Langlands.ClassicalAndExceptionalGroups

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

variable {J L X : Type*} [Fintype J] [LinearOrder J] [Group L]
  [AddCommGroup X] [Module ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X]

local notation "w" => fun _ : J ↦ (-1 : ℝ)
local notation "Qᵣ" => QuadraticMap.weightedSumSquares ℝ w
local notation "Q꜀" => QuadraticMap.weightedSumSquares ℂ (fun j ↦ (w j : ℂ))
local notation "b꜀" => Pi.basisFun ℂ J
local notation "D" => (diagonalSignsToSpecialOrthogonal (ι := J)).range

variable (C : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup J ℝ) L)
  (e : L ≃* spinGroup (QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ))))
  (hz : (e C.z : CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ)))) = -1)
  (hp : ∀ g, (C.proj g).val = LinearMap.toMatrixAlgEquiv'
    (spinVectorAction (QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ)))
      (e g) : Module.End ℝ (J → ℝ)))

local notation "Γ" => C.preimage D

include hz hp in
/-- Every genuine representation of the right covering Cartan is the
restriction of a unique complex even Clifford action. -/
theorem existsUnique_typeBRightCartan_complexCliffordAction
    (hComplex : ∀ i j, i ≠ j → (Q꜀).IsOrtho (b꜀ i) (b꜀ j))
    (δ : Representation ℂ Γ X) (hg : (preimageCover C D).IsGenuine δ) :
    ∃! F : CliffordAlgebra.even Q꜀ →ₐ[ℂ] Module.End ℂ X,
      ∀ g : Γ, F (typeBRightComplexCliffordHom e g.val) = δ g := by
  obtain ⟨R, hR, _⟩ :=
    existsUnique_spinCartanCliffordAction (-1) C e hz hp (Or.inr rfl) δ hg
  obtain ⟨F, hF, _⟩ :=
    existsUnique_complexEvenCliffordAction_of_coordinateAction (X := X) w
      (typeDCliffordCoordinate_ortho (-1)) hComplex R
  have hext (g : Γ) : F (typeBRightComplexCliffordHom e g.val) = δ g := by
    change F (complexifyCoordinateEvenClifford w
      ⟨e g.val, spinGroup.mem_even (e g.val).property⟩) = δ g
    exact (hF _).trans (hR g)
  refine ⟨F, hext, fun T hT ↦ ?_⟩
  have hlin : T.toLinearMap = F.toLinearMap :=
    LinearMap.ext_on_range (span_typeBRightCartan_complexClifford_eq_top C e hp hComplex)
      (fun g ↦ (hT g).trans (hext g).symm)
  exact AlgHom.ext (fun x ↦ DFunLike.congr_fun hlin x)

end Langlands.RealCoveringGroups
