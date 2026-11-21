import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexEvenCliffordExtension
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CliffordHalfSpinAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpinCartanClifford

/-! The right compact Cartan acts irreducibly on each explicit spin module. -/

noncomputable section

open CliffordAlgebra Matrix Module RealCoveringGroup Representation
open Langlands.ClassicalAndExceptionalGroups

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

variable {J L X : Type*} [Fintype J] [LinearOrder J] [Group L]
  [AddCommGroup X] [Module ℂ X]

local notation "SO" => Matrix.specialOrthogonalGroup J ℝ
local notation "D" => (diagonalSignsToSpecialOrthogonal (ι := J)).range
local notation "w" => fun _ : J ↦ (-1 : ℝ)
local notation "Qᵣ" => QuadraticMap.weightedSumSquares ℝ w
local notation "Q꜀" => QuadraticMap.weightedSumSquares ℂ (fun j ↦ (w j : ℂ))
local notation "b꜀" => Pi.basisFun ℂ J
local notation "Cl₀" => CliffordAlgebra.even Q꜀

variable (C : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup J ℝ) L)
  (e : L ≃* spinGroup (QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ))))
  (hp : ∀ g, (C.proj g).val = LinearMap.toMatrixAlgEquiv'
    (spinVectorAction (QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ)))
      (e g) : Module.End ℝ (J → ℝ)))

local notation "Γ" => C.preimage D

/-- The right compact factor acts through the complex even Clifford
algebra of its negative definite coordinate space. -/
def typeBRightComplexCliffordHom : L →* Cl₀ :=
  (realSpinToComplexEvenClifford w).comp e.toMonoidHom

include hp in
/-- The ordinary ordered even basis occurs in the image of the right
covering Cartan and hence its complex span is the entire even algebra. -/
theorem span_typeBRightCartan_complexClifford_eq_top
    (hComplex : ∀ i j, i ≠ j → (Q꜀).IsOrtho (b꜀ i) (b꜀ j)) :
    Submodule.span ℂ (Set.range
      ((typeBRightComplexCliffordHom e).comp (Γ).subtype)) = ⊤ := by
  let B := complexCliffordOrderedEvenBasis Q꜀ b꜀ hComplex
  apply top_unique
  rw [← B.span_eq]
  apply Submodule.span_mono
  rintro _ ⟨A, rfl⟩
  obtain ⟨g, hg⟩ := exists_spinCartan_coordinateEvenBasis_lift (-1) C e hp (Or.inr rfl) A
  refine ⟨g, ?_⟩
  change complexifyCoordinateEvenClifford w
    ⟨e g.val, spinGroup.mem_even (e g.val).property⟩ = B A
  rw [hg]
  exact complexifyCoordinateEvenClifford_basis w (typeDCliffordCoordinate_ortho (-1)) hComplex A

include hp in
/-- A surjective spin algebra action gives a genuine irreducible type
of the actual right covering Cartan. -/
theorem typeBRightCartan_irreducible_genuine_of_clifford [Nontrivial X]
    (hComplex : ∀ i j, i ≠ j → (Q꜀).IsOrtho (b꜀ i) (b꜀ j))
    (hz : (e C.z : CliffordAlgebra Qᵣ) = -1)
    (F : Cl₀ →ₐ[ℂ] Module.End ℂ X) (hF : Function.Surjective F) :
    let ρ : Representation ℂ L X := F.toMonoidHom.comp (typeBRightComplexCliffordHom e)
    IsIrreducible (ρ.comp (Γ).subtype) ∧ (preimageCover C D).IsGenuine (ρ.comp (Γ).subtype) := by
  intro ρ
  refine ⟨irreducible_of_spanning_algebraAction _ F
    (span_typeBRightCartan_complexClifford_eq_top C e hp hComplex) hF, ?_⟩
  intro x
  change F (typeBRightComplexCliffordHom e C.z) x = -x
  have h : typeBRightComplexCliffordHom e C.z = -1 := by
    apply Subtype.ext
    change complexifyCoordinateClifford w (e C.z).val = -1
    rw [hz, map_neg, map_one]
  rw [h, map_neg, map_one]
  rfl

include hp in
/-- Each of the two half-spin spaces defines a genuine irreducible
representation of the right compact Cartan. -/
theorem typeBRightCartan_explicit_halfSpin [Nonempty J]
    (hComplex : ∀ i j, i ≠ j → (Q꜀).IsOrtho (b꜀ i) (b꜀ j))
    (hz : (e C.z : CliffordAlgebra Qᵣ) = -1)
    (he : Even (Fintype.card J)) (F : CliffordAlgebra Q꜀ ≃ₐ[ℂ] Module.End ℂ X)
    (hΩ : normalizedCoordinateCliffordVolume Q꜀ b꜀ * normalizedCoordinateCliffordVolume Q꜀ b꜀ = 1)
    (ε : ℂ) (hε : ε * ε = 1) :
    let T := evenCliffordVolumeAction Q꜀ b꜀ hComplex F ε
    let ρ := T.toMonoidHom.comp (typeBRightComplexCliffordHom e)
    IsIrreducible (ρ.comp (Γ).subtype) ∧ (preimageCover C D).IsGenuine (ρ.comp (Γ).subtype) := by
  letI := nontrivial_evenCliffordVolumeEigenspace Q꜀ b꜀ hComplex F he hΩ ε hε
  exact typeBRightCartan_irreducible_genuine_of_clifford C e hp hComplex hz _
    (evenCliffordVolumeAction_surjective Q꜀ b꜀ hComplex F he hΩ ε hε)

end Langlands.RealCoveringGroups

