import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup
import Mathlib.RepresentationTheory.Basic
import Mathlib.Analysis.Complex.Basic

/-! # Complex Clifford actions of the real coordinate spin group

The real coordinate inclusion induces a homomorphism of Clifford
algebras and carries the even subalgebra into the complex even
subalgebra. Restriction of a complex even Clifford action along
this homomorphism defines an action of the original real spin group.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

open CliffordAlgebra Module

variable {I : Type*} [Fintype I] (w : I → ℝ)

local notation "Qℝ" => QuadraticMap.weightedSumSquares ℝ w
local notation "Qℂ" => QuadraticMap.weightedSumSquares ℂ (fun i ↦ (w i : ℂ))

private def realCoordinateInclusion : (I → ℝ) →ₗ[ℝ] (I → ℂ) :=
  LinearMap.pi fun i ↦ Complex.ofRealAm.toLinearMap.comp (LinearMap.proj i)

private theorem complexQuadratic_inclusion (x : I → ℝ) :
    Qℂ (realCoordinateInclusion x) = (Qℝ x : ℂ) := by
  simp only [QuadraticMap.weightedSumSquares_apply, smul_eq_mul, Complex.ofReal_sum,
    Complex.ofReal_mul]
  rfl

/-- Extension from the real diagonal Clifford form to the complex
diagonal form with the same coefficients. -/
def complexifyCoordinateClifford : CliffordAlgebra Qℝ →ₐ[ℝ] CliffordAlgebra Qℂ :=
  CliffordAlgebra.lift Qℝ
    ⟨((CliffordAlgebra.ι Qℂ).restrictScalars ℝ).comp realCoordinateInclusion, fun x ↦ by
      change CliffordAlgebra.ι Qℂ (realCoordinateInclusion x) *
          CliffordAlgebra.ι Qℂ (realCoordinateInclusion x) =
        algebraMap ℝ (CliffordAlgebra Qℂ) (Qℝ x)
      rw [CliffordAlgebra.ι_sq_scalar, complexQuadratic_inclusion w]
      exact (IsScalarTower.algebraMap_apply ℝ ℂ (CliffordAlgebra Qℂ) _).symm⟩

theorem complexifyCoordinateClifford_ι (x : I → ℝ) :
    complexifyCoordinateClifford w (CliffordAlgebra.ι Qℝ x) =
      CliffordAlgebra.ι Qℂ (realCoordinateInclusion x) :=
  CliffordAlgebra.lift_ι_apply _ _ _

/-- Complexification carries the even Clifford subalgebra into the
even Clifford subalgebra. -/
theorem complexifyCoordinateClifford_mem_even (x : CliffordAlgebra Qℝ)
    (hx : x ∈ CliffordAlgebra.even Qℝ) :
    complexifyCoordinateClifford w x ∈ CliffordAlgebra.even Qℂ := by
  change x ∈ CliffordAlgebra.evenOdd Qℝ 0 at hx
  refine CliffordAlgebra.even_induction Qℝ
    (motive := fun y _ ↦ complexifyCoordinateClifford w y ∈ CliffordAlgebra.even Qℂ) ?_ ?_ ?_ x hx
  · intro a
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply ℝ ℂ (CliffordAlgebra Qℂ)]
    exact (CliffordAlgebra.even Qℂ).algebraMap_mem _
  · intro y z _ _ hy hz
    rw [map_add]
    exact (CliffordAlgebra.even Qℂ).add_mem hy hz
  · intro u v y _ hy
    rw [map_mul, map_mul, complexifyCoordinateClifford_ι, complexifyCoordinateClifford_ι]
    exact (CliffordAlgebra.even Qℂ).mul_mem (CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero Qℂ _ _) hy

/-- The original real spin group acts by multiplication through the
complex even Clifford algebra of its quadratic space. -/
def realSpinToComplexEvenClifford : spinGroup Qℝ →* CliffordAlgebra.even Qℂ where
  toFun g := ⟨complexifyCoordinateClifford w g.val,
    complexifyCoordinateClifford_mem_even w g.val (spinGroup.mem_even g.property)⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' g h := Subtype.ext (map_mul _ g.val h.val)

variable {X : Type*} [AddCommGroup X] [Module ℂ X]

/-- A complex even Clifford module defines a representation of the
real spin group of the coordinate form. -/
def realSpinRepresentationOfClifford (F : CliffordAlgebra.even Qℂ →ₐ[ℂ] Module.End ℂ X) :
    Representation ℂ (spinGroup Qℝ) X :=
  F.toMonoidHom.comp (realSpinToComplexEvenClifford w)

/-- The real scalar $-1$, whenever regarded as a spin element, acts
on the Clifford module by the scalar $-1$. -/
theorem realSpinRepresentationOfClifford_scalar_neg
    (F : CliffordAlgebra.even Qℂ →ₐ[ℂ] Module.End ℂ X)
    (z : spinGroup Qℝ) (hz : z.val = -1) :
    realSpinRepresentationOfClifford w F z = -1 := by
  have he : realSpinToComplexEvenClifford w z = -1 := by
    apply Subtype.ext
    change complexifyCoordinateClifford w z.val = -1
    rw [hz, map_neg, map_one]
  change F (realSpinToComplexEvenClifford w z) = -1
  rw [he, map_neg, map_one]

end Langlands.RealCoveringGroups
