import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBRightCartanComplexAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteSpanningFullEndAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteCoveringSubgroups

/-! Exhaustion of genuine right Cartan types by a full spin endomorphism action. -/

noncomputable section

open CliffordAlgebra Matrix Module RealCoveringGroup Representation
open Langlands.ClassicalAndExceptionalGroups

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

variable {J L X V : Type*} [Fintype J] [LinearOrder J] [Group L]
  [AddCommGroup X] [Module ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X]
  [AddCommGroup V] [Module ℂ V] [Nontrivial V]

local notation "w" => fun _ : J ↦ (-1 : ℝ)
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
/-- If the explicit even Clifford action is the full spin endomorphism
algebra, every genuine irreducible representation of the actual right
Cartan extends to an equivalent full compact spin representation. -/
theorem typeBRightCartan_equiv_spin_of_evenCliffordEquiv
    (hComplex : ∀ i j, i ≠ j → (Q꜀).IsOrtho (b꜀ i) (b꜀ j))
    (E : CliffordAlgebra.even Q꜀ ≃ₐ[ℂ] Module.End ℂ V)
    (δ : Representation ℂ Γ X) [IsIrreducible δ]
    (hg : (preimageCover C D).IsGenuine δ) :
    ∃ T : CliffordAlgebra.even Q꜀ →ₐ[ℂ] Module.End ℂ X,
      (T.toMonoidHom.comp (typeBRightComplexCliffordHom e)).comp (Γ).subtype = δ ∧
      Nonempty (Representation.Equiv
        (T.toMonoidHom.comp (typeBRightComplexCliffordHom e))
        (E.toAlgHom.toMonoidHom.comp (typeBRightComplexCliffordHom e))) := by
  letI : Finite D :=
    Finite.of_surjective _ (diagonalSignsToSpecialOrthogonal (ι := J)).rangeRestrict_surjective
  letI : Finite C.proj.ker := proj_ker_finite C
  letI : Finite Γ := finite_comap_of_finite_ker C.proj D
  obtain ⟨T, hT, _⟩ :=
    existsUnique_typeBRightCartan_complexCliffordAction C e hz hp hComplex δ hg
  have hrestr :
      (T.toMonoidHom.comp (typeBRightComplexCliffordHom e)).comp (Γ).subtype = δ := by
    apply MonoidHom.ext
    intro g
    exact hT g
  letI : IsIrreducible
      ((T.toMonoidHom.comp (typeBRightComplexCliffordHom e)).comp (Γ).subtype) :=
    hrestr.symm ▸ inferInstance
  refine ⟨T, hrestr, ?_⟩
  exact nonempty_equiv_of_finite_spanning_fullEnd_action (Γ).subtype
    (typeBRightComplexCliffordHom e)
    (span_typeBRightCartan_complexClifford_eq_top C e hp hComplex) T E

end Langlands.RealCoveringGroups
