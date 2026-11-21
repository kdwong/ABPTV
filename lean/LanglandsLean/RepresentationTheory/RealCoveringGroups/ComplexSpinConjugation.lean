import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealSpinCliffordAction
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SpinVectorAction

/-! Clifford conjugation and scalar extension of the vector representation. -/

noncomputable section

namespace Langlands.RealCoveringGroups

open CliffordAlgebra Module Langlands.ClassicalAndExceptionalGroups

variable {I : Type*} [Fintype I] [DecidableEq I] (w : I → ℝ)

local notation "Qℝ" => QuadraticMap.weightedSumSquares ℝ w
local notation "Qℂ" => QuadraticMap.weightedSumSquares ℂ (fun i ↦ (w i : ℂ))
local notation "Cl" => CliffordAlgebra Qℂ

/-- A real spin element gives a unit of the complex Clifford algebra. -/
def complexCoordinateSpinUnit (g : spinGroup Qℝ) : Clˣ where
  val := complexifyCoordinateClifford w g.val
  inv := complexifyCoordinateClifford w g⁻¹.val
  val_inv := by
    rw [← map_mul]
    exact (congrArg (fun h : spinGroup Qℝ ↦ complexifyCoordinateClifford w h.val)
      (mul_inv_cancel g)).trans (map_one _)
  inv_val := by
    rw [← map_mul]
    exact (congrArg (fun h : spinGroup Qℝ ↦ complexifyCoordinateClifford w h.val)
      (inv_mul_cancel g)).trans (map_one _)

omit [DecidableEq I] in
theorem complexCoordinateSpinUnit_mem_even (g : spinGroup Qℝ) :
    (complexCoordinateSpinUnit w g : Cl) ∈ CliffordAlgebra.even Qℂ :=
  (realSpinToComplexEvenClifford w g).property

/-- The complex scalar extension of the real coordinate vector action. -/
def complexCoordinateSpinLinear (g : spinGroup Qℝ) : Module.End ℂ (I → ℂ) :=
  (Pi.basisFun ℂ I).constr ℂ fun i j ↦
    (((spinVectorAction Qℝ g : Module.End ℝ (I → ℝ))
      (Pi.basisFun ℝ I i)) j : ℂ)

private theorem complexCoordinateSpinLinear_apply_basis (g : spinGroup Qℝ) (i : I) :
    complexCoordinateSpinLinear w g (Pi.basisFun ℂ I i) =
      fun j ↦ (((spinVectorAction Qℝ g : Module.End ℝ (I → ℝ))
        (Pi.basisFun ℝ I i)) j : ℂ) := by
  simp [complexCoordinateSpinLinear]

/-- Clifford conjugation by the complexified spin element extends the
complex coordinate vector action. -/
theorem iota_complexCoordinateSpinLinear (g : spinGroup Qℝ) (x : I → ℂ) :
    CliffordAlgebra.ι Qℂ (complexCoordinateSpinLinear w g x) =
      (complexCoordinateSpinUnit w g : Cl) * CliffordAlgebra.ι Qℂ x *
        ↑((complexCoordinateSpinUnit w g)⁻¹) := by
  let u := complexCoordinateSpinUnit w g
  let L := (CliffordAlgebra.ι Qℂ).comp (complexCoordinateSpinLinear w g)
  let R := ((LinearMap.mulRight ℂ (↑u⁻¹ : Cl)).comp
    (LinearMap.mulLeft ℂ (↑u : Cl))).comp (CliffordAlgebra.ι Qℂ)
  change L x = R x
  suffices h : L = R from LinearMap.congr_fun h x
  apply (Pi.basisFun ℂ I).ext
  intro i
  change CliffordAlgebra.ι Qℂ (complexCoordinateSpinLinear w g (Pi.basisFun ℂ I i)) = _
  rw [complexCoordinateSpinLinear_apply_basis]
  have h := congrArg (complexifyCoordinateClifford w)
    (ι_spinVectorAction Qℝ g (Pi.basisFun ℝ I i))
  rw [map_mul, map_mul, complexifyCoordinateClifford_ι, complexifyCoordinateClifford_ι] at h
  have hb : (fun j ↦ ((Pi.basisFun ℝ I i j : ℝ) : ℂ)) = Pi.basisFun ℂ I i := by
    ext j
    by_cases h : j = i <;> simp [Pi.basisFun_apply, h]
  change CliffordAlgebra.ι Qℂ _ =
    (u : Cl) * CliffordAlgebra.ι Qℂ (Pi.basisFun ℂ I i) * ↑u⁻¹
  rw [← hb]
  exact h

/-- The complex coordinate vector action preserves the complex quadratic
form. -/
def complexCoordinateSpinIsometry (g : spinGroup Qℝ) : Qℂ →qᵢ Qℂ where
  toLinearMap := complexCoordinateSpinLinear w g
  map_app' x := by
    let u := complexCoordinateSpinUnit w g
    have hun : (↑u⁻¹ : Cl) * ↑u = 1 := u.inv_val
    have huv : (↑u : Cl) * ↑u⁻¹ = 1 := u.val_inv
    change Qℂ (complexCoordinateSpinLinear w g x) = Qℂ x
    apply (algebraMap ℂ Cl).injective
    rw [← CliffordAlgebra.ι_sq_scalar, iota_complexCoordinateSpinLinear]
    change ((↑u : Cl) * CliffordAlgebra.ι Qℂ x * ↑u⁻¹) *
      ((↑u : Cl) * CliffordAlgebra.ι Qℂ x * ↑u⁻¹) = _
    calc
      _ = (↑u : Cl) * (CliffordAlgebra.ι Qℂ x *
            ((↑u⁻¹ : Cl) * ↑u) * CliffordAlgebra.ι Qℂ x) * ↑u⁻¹ := by
              simp only [mul_assoc]
      _ = _ := by
        rw [hun, mul_one, CliffordAlgebra.ι_sq_scalar,
          (Algebra.commutes (Qℂ x) (↑u : Cl)).symm, mul_assoc, huv, mul_one]

private def complexCoordinateSpinConjugation (g : spinGroup Qℝ) : Cl →ₐ[ℂ] Cl :=
  let u := complexCoordinateSpinUnit w g
  AlgHom.ofLinearMap ((LinearMap.mulRight ℂ (↑u⁻¹ : Cl)).comp (LinearMap.mulLeft ℂ (↑u : Cl)))
    (show (↑u : Cl) * 1 * ↑u⁻¹ = 1 by rw [mul_one]; exact u.val_inv)
    (fun x y ↦ show (↑u : Cl) * (x * y) * ↑u⁻¹ =
      ((↑u : Cl) * x * ↑u⁻¹) * ((↑u : Cl) * y * ↑u⁻¹) by
        have h : (↑u⁻¹ : Cl) * ↑u = 1 := u.inv_val
        simp only [mul_assoc, ← mul_assoc (↑u⁻¹ : Cl) (↑u : Cl), h, one_mul])

/-- On the whole Clifford algebra the natural map of the complexified
vector isometry is conjugation by the real spin element. -/
theorem cliffordMap_complexCoordinateSpinIsometry (g : spinGroup Qℝ) (z : Cl) :
    CliffordAlgebra.map (complexCoordinateSpinIsometry w g) z =
      (complexCoordinateSpinUnit w g : Cl) * z * ↑((complexCoordinateSpinUnit w g)⁻¹) := by
  have h : CliffordAlgebra.map (complexCoordinateSpinIsometry w g) =
      complexCoordinateSpinConjugation w g := by
    apply CliffordAlgebra.hom_ext
    apply LinearMap.ext
    intro x
    change CliffordAlgebra.map (complexCoordinateSpinIsometry w g) (CliffordAlgebra.ι Qℂ x) = _
    rw [CliffordAlgebra.map_apply_ι]
    exact iota_complexCoordinateSpinLinear w g x
  exact DFunLike.congr_fun h z

end Langlands.RealCoveringGroups
