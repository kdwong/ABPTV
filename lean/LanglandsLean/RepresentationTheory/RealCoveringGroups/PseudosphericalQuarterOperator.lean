import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalEndpointRelations
import Mathlib.Tactic.NoncommRing

/-! # Intertwining by the quarter operator before integration -/

noncomputable section

namespace Langlands.RealCoveringGroups

variable {M V : Type*} [Group M] [AddCommGroup V] [Module ℂ V]

private theorem map_inv_eq_neg_of_mul_self_eq_neg_one
    (δ : Representation ℂ M V) (m : M) (hS : δ m * δ m = -1) :
    δ m⁻¹ = -δ m := by
  have h : δ m⁻¹ * (δ m * δ m) = δ m := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  rw [hS, mul_neg, mul_one] at h
  exact neg_eq_iff_eq_neg.mp h

/-- The quarter operator is the identity plus twice the prescribed
infinitesimal operator. Its scalar normalization is immaterial to conjugation.

Blueprint: unitary_shimura.pseudospherical_quarter_equivariance
-/
def pseudosphericalQuarterOperator (δ : Representation ℂ M V) (m : M) :
    Module.End ℂ V :=
  1 + (2 : ℂ) • pseudosphericalEndpointOperator δ m

/-- If the endpoint squares to the covering element acting as minus the
identity, the prescribed infinitesimal operator is half the endpoint action.

Blueprint: unitary_shimura.pseudospherical_quarter_equivariance
-/
theorem pseudosphericalEndpointOperator_eq_half_smul_of_square_eq_kernel
    (δ : Representation ℂ M V) (m z : M) (hz : δ z = -1) (hsq : m ^ 2 = z) :
    pseudosphericalEndpointOperator δ m = (1 / 2 : ℂ) • δ m := by
  have hS : δ m * δ m = -1 := by rw [← map_mul, ← pow_two, hsq, hz]
  rw [pseudosphericalEndpointOperator, map_inv_eq_neg_of_mul_self_eq_neg_one δ m hS,
    sub_neg_eq_add, ← two_smul ℂ, smul_smul]
  norm_num

/-- The quarter operator intertwines the endpoint action of an element
conjugating the rotation parameter by the indicated sign.

Blueprint: unitary_shimura.pseudospherical_quarter_equivariance
-/
theorem pseudosphericalQuarterOperator_mul_endpoint
    (δ : Representation ℂ M V) (m n z : M) (hz : δ z = -1)
    (hsq : m ^ 2 = 1 ∨ m ^ 2 = z)
    (hps : ¬ Module.End.HasEigenvalue (δ m) (-1 : ℂ)) (ε : Bool)
    (hconj : n * m * n⁻¹ = if ε then m else m⁻¹) :
    pseudosphericalQuarterOperator δ m * δ n =
      δ (if ε then n else m * n) * pseudosphericalQuarterOperator δ m := by
  rcases pseudosphericalEndpointOperator_zero_or_half_smul δ m z hz hsq hps with
    ⟨hm, hD⟩ | ⟨hs, hD⟩
  · cases ε <;> simp [pseudosphericalQuarterOperator, hD, hm, map_mul]
  · have hU : pseudosphericalQuarterOperator δ m = 1 + δ m := by
      rw [pseudosphericalQuarterOperator, hD, smul_smul]
      norm_num
    have he : δ n * δ m = δ (if ε then m else m⁻¹) * δ n := by
      rw [← map_mul, ← map_mul, (mul_inv_eq_iff_eq_mul).mp hconj]
    cases ε
    · have hInv := map_inv_eq_neg_of_mul_self_eq_neg_one δ m hs
      have ha : δ n * δ m = -(δ m * δ n) := by
        simpa only [Bool.false_eq_true, if_false, hInv, neg_mul] using he
      have htriple : δ m * δ n * δ m = δ n := by
        rw [mul_assoc, ha, mul_neg, ← mul_assoc, hs, neg_mul, one_mul, neg_neg]
      simp only [hU, Bool.false_eq_true, if_false, map_mul, add_mul, mul_add,
        one_mul, mul_one, htriple]
      exact add_comm _ _
    · have hcomm : δ n * δ m = δ m * δ n := by simpa using he
      simp only [hU, if_true, add_mul, mul_add, one_mul, mul_one, hcomm]

/-- For an endomorphism of square minus the identity, the two intertwining
relations express the commutator as a difference of conjugates.

Blueprint: unitary_shimura.pseudospherical_quarter_equivariance
-/
theorem sub_eq_commutator_of_quarter_intertwining
    (S Y Yplus Yminus : Module.End ℂ V) (hS : S * S = -1)
    (hp : (1 + S) * Y = Yplus * (1 + S))
    (hm : (1 + S) * Yminus = Y * (1 + S)) :
    S * Y - Y * S = Yplus - Yminus := by
  have hright : (1 + S) * (1 - S) = (2 : ℂ) • (1 : Module.End ℂ V) := by
    calc
      (1 + S) * (1 - S) = 1 - S * S := by noncomm_ring
      _ = _ := by rw [hS, sub_neg_eq_add, two_smul]
  have hleft : (1 - S) * (1 + S) = (2 : ℂ) • (1 : Module.End ℂ V) := by
    calc
      (1 - S) * (1 + S) = 1 - S * S := by noncomm_ring
      _ = _ := by rw [hS, sub_neg_eq_add, two_smul]
  have hp' : (1 + S) * Y * (1 - S) = (2 : ℂ) • Yplus := by
    rw [hp, mul_assoc, hright, Algebra.mul_smul_comm, mul_one]
  have hm' : (1 - S) * Y * (1 + S) = (2 : ℂ) • Yminus := by
    rw [mul_assoc, ← hm, ← mul_assoc, hleft, Algebra.smul_mul_assoc, one_mul]
  have hdiff : (1 + S) * Y * (1 - S) - (1 - S) * Y * (1 + S) =
      (2 : ℂ) • (S * Y - Y * S) := by
    rw [two_smul]
    noncomm_ring
  have h := congrArg ((1 / 2 : ℂ) • ·)
    (hdiff.symm.trans ((congrArg₂ (· - ·) hp' hm').trans (smul_sub _ _ _).symm))
  simpa only [smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul] using h

end Langlands.RealCoveringGroups
