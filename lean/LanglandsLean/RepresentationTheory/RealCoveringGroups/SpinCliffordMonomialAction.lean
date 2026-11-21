import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.RepresentationTheory.Basic
import Mathlib.Tactic.NormNum

/-! # Maps between the two spin representations from ordered Clifford products -/

noncomputable section

open CliffordAlgebra Module Representation

namespace Langlands.RealCoveringGroups

variable {E V : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup V]
  [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

private local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)

variable {Q : QuadraticForm ℝ E}
local notation "C" => CliffordAlgebra Q
local notation "C₀" => CliffordAlgebra.even Q

private theorem clifford_mem_even_of_involute_eq (x : C) (h : involute x = x) : x ∈ C₀ := by
  change x ∈ evenOdd Q 0
  have hh : x ∈ evenOdd Q 0 ⊔ evenOdd Q 1 := by
    rw [(evenOdd_isCompl Q).sup_eq_top]
    trivial
  obtain ⟨x₀, hx₀, x₁, hx₁, rfl⟩ := Submodule.mem_sup.mp hh
  have he : x₀ + -x₁ = x₀ + x₁ := by
    simpa only [map_add, involute_eq_of_mem_even hx₀, involute_eq_of_mem_odd hx₁] using h
  have hz : (2 : ℝ) • x₁ = 0 := by
    rw [two_smul]
    calc
      x₁ + x₁ = x₁ + -x₁ := congrArg (x₁ + ·) (add_left_cancel he).symm
      _ = 0 := add_neg_cancel x₁
  rw [(smul_eq_zero.mp hz).resolve_left (by norm_num), add_zero]
  exact hx₀

private theorem involute_coe_inv {u : Cˣ} {a : ℝ} (ha : a * a = 1)
    (hu : involute (u : C) = a • (u : C)) :
    involute (↑(u⁻¹) : C) = a • (↑(u⁻¹) : C) := by
  have h : involute (↑(u⁻¹) : C) * (u : C) = (a • (↑(u⁻¹) : C)) * (u : C) := by
    calc
      _ = (a * a) • (involute (↑(u⁻¹) : C) * (u : C)) := by rw [ha, one_smul]
      _ = a • (involute (↑(u⁻¹) : C) * involute (u : C)) := by
        rw [hu, mul_smul_comm, smul_smul]
      _ = a • (1 : C) := by rw [← map_mul, Units.inv_mul, map_one]
      _ = _ := by rw [smul_mul_assoc, Units.inv_mul]
  have he := congrArg (· * (↑(u⁻¹) : C)) h
  simpa only [mul_assoc, Units.mul_inv, mul_one] using he

private def evenCliffordOfFixed (x : C) (hx : involute x = x) : C₀ :=
  ⟨x, clifford_mem_even_of_involute_eq x hx⟩

private theorem involute_conjugate_eq (u : Cˣ) (a : ℝ) (ha : a * a = 1)
    (hu : involute (u : C) = a • (u : C)) (x : C₀) :
    involute ((↑(u⁻¹) : C) * x.val * (u : C)) = (↑(u⁻¹) : C) * x.val * (u : C) := by
  rw [map_mul, map_mul, involute_coe_inv ha hu, involute_eq_of_mem_even x.property, hu,
    smul_mul_assoc, smul_mul_smul_comm, ha, one_smul]

/-- Conjugation by a homogeneous Clifford unit preserves the even algebra. -/
def evenCliffordConjugation (u : Cˣ) (a : ℝ) (ha : a * a = 1)
    (hu : involute (u : C) = a • (u : C)) : C₀ →ₐ[ℝ] C₀ where
  toFun x := evenCliffordOfFixed _ (involute_conjugate_eq u a ha hu x)
  map_one' := Subtype.ext (by change (↑(u⁻¹) : C) * 1 * (u : C) = 1; simp)
  map_mul' x y := Subtype.ext (by
    change (↑(u⁻¹) : C) * (x.val * y.val) * (u : C) =
      ((↑(u⁻¹) : C) * x.val * (u : C)) * ((↑(u⁻¹) : C) * y.val * (u : C))
    simp only [mul_assoc, Units.mul_inv_cancel_left])
  map_zero' := Subtype.ext (by change (↑(u⁻¹) : C) * 0 * (u : C) = 0; simp)
  map_add' x y := Subtype.ext (by
    change (↑(u⁻¹) : C) * (x.val + y.val) * (u : C) = _
    rw [mul_add, add_mul]; rfl)
  commutes' r := Subtype.ext (by
    change (↑(u⁻¹) : C) * algebraMap ℝ C r * (u : C) = algebraMap ℝ C r
    rw [← Algebra.commutes r (↑(u⁻¹) : C), mul_assoc, Units.inv_mul, mul_one])

@[simp] theorem evenCliffordConjugation_val (u : Cˣ) (a : ℝ) (ha : a * a = 1)
    (hu : involute (u : C) = a • (u : C)) (x : C₀) :
    (evenCliffordConjugation u a ha hu x).val = (↑(u⁻¹) : C) * x.val * (u : C) := rfl

/-- The product of a homogeneous unit inverse and a unit of the same
parity is a unit in the even Clifford algebra. -/
def evenCliffordRelativeUnit (u v : Cˣ) (a : ℝ) (ha : a * a = 1)
    (hu : involute (u : C) = a • (u : C)) (hv : involute (v : C) = a • (v : C)) : C₀ˣ where
  val := evenCliffordOfFixed ((↑(u⁻¹) : C) * (v : C)) (by
    rw [map_mul, involute_coe_inv ha hu, hv, smul_mul_smul_comm, ha, one_smul])
  inv := evenCliffordOfFixed ((↑(v⁻¹) : C) * (u : C)) (by
    rw [map_mul, involute_coe_inv ha hv, hu, smul_mul_smul_comm, ha, one_smul])
  val_inv := Subtype.ext (by
    change ((↑(u⁻¹) : C) * (v : C)) * ((↑(v⁻¹) : C) * (u : C)) = 1
    simp [mul_assoc])
  inv_val := Subtype.ext (by
    change ((↑(v⁻¹) : C) * (u : C)) * ((↑(u⁻¹) : C) * (v : C)) = 1
    simp [mul_assoc])

/-- The action of the actual spin group induced by an even Clifford action. -/
def evenCliffordSpinInclusion : spinGroup Q →* C₀ where
  toFun x := ⟨x.val, spinGroup.mem_even x.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

variable (ρ : CliffordAlgebra.even Q →ₐ[ℝ] Module.End ℂ V)
  (u : (CliffordAlgebra Q)ˣ) (a : ℝ) (ha : a * a = 1)
  (hu : involute (u : CliffordAlgebra Q) = a • (u : CliffordAlgebra Q))

/-- The spin action conjugated by a unit of the parity of the exterior degree. -/
def cliffordConjugatedSpinRepresentation : Representation ℂ (spinGroup Q) V :=
  ρ.toMonoidHom.comp ((evenCliffordConjugation u a ha hu).toMonoidHom.comp evenCliffordSpinInclusion)

/-- The relative even product acts by an invertible map from the original
spin action to the space of its conjugated spin action. -/
def cliffordMonomialSpinMap (v : Cˣ) (hv : involute (v : C) = a • (v : C)) : V ≃ₗ[ℂ] V :=
  LinearMap.GeneralLinearGroup.toLinearEquiv
    (Units.map ρ.toMonoidHom (evenCliffordRelativeUnit u v a ha hu hv))

set_option backward.isDefEq.respectTransparency false in
/-- Conjugation of the ordered Clifford products gives the covariance of
the maps between the spin actions. -/
theorem cliffordMonomialSpinMap_covariance (g : spinGroup Q)
    (v w : Cˣ) (hv : involute (v : C) = a • (v : C))
    (hw : involute (w : C) = a • (w : C)) (c : ℝ)
    (h : (g : C) * (v : C) = c • ((w : C) * (g : C))) (x : V) :
    cliffordConjugatedSpinRepresentation ρ u a ha hu g
      (cliffordMonomialSpinMap ρ u a ha hu v hv x) =
      c • cliffordMonomialSpinMap ρ u a ha hu w hw
        (ρ (evenCliffordSpinInclusion g) x) := by
  let g₀ := evenCliffordSpinInclusion g
  let U := evenCliffordConjugation u a ha hu g₀
  let V₀ := (evenCliffordRelativeUnit u v a ha hu hv).val
  let W := (evenCliffordRelativeUnit u w a ha hu hw).val
  have hmul : U * V₀ = c • (W * g₀) := by
    apply Subtype.ext
    change ((↑(u⁻¹) : C) * (g : C) * (u : C)) * ((↑(u⁻¹) : C) * (v : C)) =
      c • (((↑(u⁻¹) : C) * (w : C)) * (g : C))
    calc
      _ = (↑(u⁻¹) : C) * ((g : C) * (v : C)) := by
        simp only [mul_assoc, Units.mul_inv_cancel_left]
      _ = _ := by rw [h, mul_smul_comm, ← mul_assoc]
  change ρ U (ρ V₀ x) = c • ρ W (ρ g₀ x)
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, hmul, map_smul]
  rfl

end Langlands.RealCoveringGroups
