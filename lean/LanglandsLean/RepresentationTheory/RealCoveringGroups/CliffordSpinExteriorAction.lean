import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.Analysis.Complex.Basic

/-! # The exterior algebra action of a complex Clifford algebra

Exterior multiplication and contraction realize the action in paired
coordinates. A remaining orthogonal coordinate acts by the grade
involution multiplied by the imaginary unit.
-/

noncomputable section

open CliffordAlgebra Module

namespace Langlands.RealCoveringGroups

variable {V M : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]

local notation "E" => ExteriorAlgebra ℂ V
local notation "Q₀" => (0 : QuadraticForm ℂ V)

/-- The grade involution is the identity on even exterior degree and
minus the identity on odd exterior degree. -/
abbrev exteriorParity : Module.End ℂ (ExteriorAlgebra ℂ V) :=
  (CliffordAlgebra.involute (Q := (0 : QuadraticForm ℂ V))).toLinearMap

/-- Creation by a vector and contraction by a covector, viewed together
as a linear endomorphism of the exterior algebra. -/
def exteriorCreationContraction (v : V) (d : Module.Dual ℂ V) : Module.End ℂ E :=
  LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ v) + CliffordAlgebra.contractLeft d

theorem exteriorCreationContraction_square (v : V) (d : Module.Dual ℂ V) (x : E) :
    exteriorCreationContraction v d (exteriorCreationContraction v d x) = d v • x := by
  change ExteriorAlgebra.ι ℂ v *
      (ExteriorAlgebra.ι ℂ v * x + CliffordAlgebra.contractLeft d x) +
      CliffordAlgebra.contractLeft d (ExteriorAlgebra.ι ℂ v * x +
        CliffordAlgebra.contractLeft d x) = _
  rw [mul_add, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul, zero_add, map_add,
    CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_contractLeft, add_zero]
  abel

private theorem exteriorParity_contractLeft (d : Module.Dual ℂ V) (x : E) :
    exteriorParity (CliffordAlgebra.contractLeft d x) =
      -CliffordAlgebra.contractLeft d (exteriorParity x) := by
  change CliffordAlgebra.involute (CliffordAlgebra.contractLeft d x) =
    -CliffordAlgebra.contractLeft d (CliffordAlgebra.involute x)
  induction x using CliffordAlgebra.left_induction with
  | algebraMap =>
    simp [CliffordAlgebra.contractLeft_algebraMap]
  | add a b ha hb =>
    rw [map_add, map_add, map_add, map_add, ha, hb, neg_add]
  | ι_mul v x hx =>
    rw [CliffordAlgebra.contractLeft_ι_mul, map_sub, map_smul, map_mul,
      CliffordAlgebra.involute_ι, hx, neg_mul, mul_neg, neg_neg, map_mul,
      CliffordAlgebra.involute_ι, neg_mul, map_neg, neg_neg, CliffordAlgebra.contractLeft_ι_mul]

theorem exteriorParity_creationContraction (v : V) (d : Module.Dual ℂ V) (x : E) :
    exteriorParity (exteriorCreationContraction v d x) =
      -exteriorCreationContraction v d (exteriorParity x) := by
  change CliffordAlgebra.involute (ExteriorAlgebra.ι ℂ v * x +
    CliffordAlgebra.contractLeft d x) = -(_ * _ + _)
  have h := exteriorParity_contractLeft d x
  change CliffordAlgebra.involute (CliffordAlgebra.contractLeft d x) =
    -CliffordAlgebra.contractLeft d (CliffordAlgebra.involute x) at h
  rw [map_add, map_mul, CliffordAlgebra.involute_ι, neg_mul, h, neg_add]
  rfl

private def exteriorSpinGenerator (a : M →ₗ[ℂ] V) (b : M →ₗ[ℂ] Module.Dual ℂ V)
    (c : M →ₗ[ℂ] ℂ) : M →ₗ[ℂ] Module.End ℂ E where
  toFun x := exteriorCreationContraction (a x) (b x) + (Complex.I * c x) • exteriorParity
  map_add' x y := by
    ext u
    simp only [exteriorCreationContraction, LinearMap.add_apply, map_add,
      LinearMap.mulLeft_apply, add_mul, mul_add, add_smul, LinearMap.smul_apply]
    abel
  map_smul' z x := by
    ext u
    simp only [exteriorCreationContraction, LinearMap.add_apply, map_smul,
      LinearMap.mulLeft_apply, smul_mul_assoc, LinearMap.smul_apply, RingHom.id_apply,
      smul_eq_mul, smul_add, smul_smul]
    congr 1
    ring

/-- The Clifford action on the exterior algebra for a paired vector and
covector and an optional orthogonal coordinate of quadratic value minus
one. The latter coordinate is zero in the even-dimensional realization. -/
def cliffordSpinExteriorAction (Q : QuadraticForm ℂ M)
    (a : M →ₗ[ℂ] V) (b : M →ₗ[ℂ] Module.Dual ℂ V) (c : M →ₗ[ℂ] ℂ)
    (hQ : ∀ x, Q x = b x (a x) - c x ^ 2) :
    CliffordAlgebra Q →ₐ[ℂ] Module.End ℂ E :=
  CliffordAlgebra.lift Q ⟨exteriorSpinGenerator a b c, fun x ↦ by
    ext u
    let T := exteriorCreationContraction (a x) (b x)
    let z := Complex.I * c x
    change T (T u + z • exteriorParity u) +
      z • exteriorParity (T u + z • exteriorParity u) = Q x • u
    have hzz : z * z = -(c x ^ 2) := by
      dsimp [z]
      rw [mul_mul_mul_comm, Complex.I_mul_I, neg_one_mul, pow_two]
    rw [map_add, map_smul, map_add, map_smul,
      exteriorCreationContraction_square, exteriorParity_creationContraction]
    have hp : exteriorParity (exteriorParity u) = u := CliffordAlgebra.involute_involute u
    rw [hp, smul_add, smul_neg, smul_smul, hzz, hQ, sub_smul, neg_smul]
    abel⟩

theorem cliffordSpinExteriorAction_ι (Q : QuadraticForm ℂ M)
    (a : M →ₗ[ℂ] V) (b : M →ₗ[ℂ] Module.Dual ℂ V) (c : M →ₗ[ℂ] ℂ)
    (hQ : ∀ x, Q x = b x (a x) - c x ^ 2) (x : M) :
    cliffordSpinExteriorAction Q a b c hQ (CliffordAlgebra.ι Q x) =
      exteriorCreationContraction (a x) (b x) + (Complex.I * c x) • exteriorParity :=
  CliffordAlgebra.lift_ι_apply _ _ _

end Langlands.RealCoveringGroups
