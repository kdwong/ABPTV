import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RestrictedHalfSum

/-! # Adjoint weights of localized root operators -/

noncomputable section

namespace Langlands.RealCoveringGroups.Bruhat

variable {R : Type*} [Ring R] [Algebra ℂ R] {h u v : R} {a b : ℂ}

/-- Adjoint weights add under multiplication.

Blueprint: unitary_shimura.inverse_commutator
-/
theorem commutator_mul (hu : h * u - u * h = a • u) (hv : h * v - v * h = b • v) :
    h * (u * v) - u * v * h = (a+b) • (u*v) := by
  rw [add_smul, ← smul_mul_assoc, ← mul_smul_comm b u v, ← hu, ← hv,
    sub_mul, mul_sub, mul_assoc, mul_assoc, mul_assoc]
  abel

/-- The grading on a power in an associative algebra.

Blueprint: unitary_shimura.inverse_commutator
-/
theorem commutator_pow (hu : h * u - u * h = a • u) (n : ℕ) :
    h * u^n - u^n * h = ((n : ℂ) * a) • u^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact commutator_mul ih hu

/-- The inverse of a root operator has the opposite weight.

Blueprint: unitary_shimura.inverse_commutator
-/
theorem commutator_inverse (e : Rˣ) (he : h * e.val - e.val * h = a • e.val) :
    h * (↑e⁻¹ : R) - (↑e⁻¹ : R) * h = (-a) • (↑e⁻¹ : R) := by
  have hh := congrArg (fun z : R ↦ (↑e⁻¹ : R) * z * (↑e⁻¹ : R)) he
  change (↑e⁻¹ : R) * (h * e - e * h) * ↑e⁻¹ = (↑e⁻¹ : R) * (a • (e : R)) * ↑e⁻¹ at hh
  rw [mul_sub, ← mul_assoc _ (e : R) h, Units.inv_mul, one_mul, sub_mul,
    mul_assoc _ (h * (e : R)), mul_assoc h, Units.mul_inv, mul_one, mul_smul_comm,
    Units.inv_mul, smul_mul_assoc, one_mul] at hh
  rw [neg_smul, ← hh, neg_sub]

/-- A localization at a root of weight $a$ contributes $-na$ in degree $-n$.

Blueprint: unitary_shimura.inverse_commutator
-/
theorem commutator_inverse_power (e : Rˣ) (he : h * e.val - e.val * h = a • e.val) (n : ℕ) :
    h * (↑e⁻¹ : R)^n - (↑e⁻¹ : R)^n * h = (-((n : ℂ) * a)) • (↑e⁻¹ : R)^n := by
  rw [← mul_neg]
  exact commutator_pow (commutator_inverse e he) n

end Langlands.RealCoveringGroups.Bruhat
