import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootElementSpectral
import Mathlib.Algebra.Lie.Free
import Mathlib.Algebra.Lie.Quotient

/-!
# Bracket relations for pseudospherical endpoint operators

The endpoint difference gives the prescribed infinitesimal action in
Proposition 5.2. Signed conjugation and the two possible squares of an
endpoint give the four finite-type relations of Berman.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {M V : Type*} [Group M] [AddCommGroup V] [Module ℂ V]

/-- The operator prescribed by a pseudospherical endpoint.

Blueprint: unitary_shimura.pseudospherical_endpoint_relations
-/
def pseudosphericalEndpointOperator (ρ : Representation ℂ M V) (m : M) :
    Module.End ℂ V :=
  (1 / 4 : ℂ) • (ρ m - ρ m⁻¹)

/-- Inverting the endpoint negates its prescribed infinitesimal operator.

Blueprint: unitary_shimura.pseudospherical_endpoint_relations
-/
theorem pseudosphericalEndpointOperator_inv (ρ : Representation ℂ M V) (m : M) :
    pseudosphericalEndpointOperator ρ m⁻¹ = -pseudosphericalEndpointOperator ρ m := by
  rw [pseudosphericalEndpointOperator, pseudosphericalEndpointOperator, inv_inv,
    ← smul_neg, neg_sub]

/-- An intertwiner of endpoint actions intertwines the prescribed operators.

Blueprint: unitary_shimura.pseudospherical_endpoint_relations
-/
theorem pseudosphericalEndpointOperator_semiconj (ρ : Representation ℂ M V) (m n : M)
    (A : Module.End ℂ V) (h : A * ρ m = ρ n * A) :
    A * pseudosphericalEndpointOperator ρ m = pseudosphericalEndpointOperator ρ n * A := by
  have h' : SemiconjBy A ↑(ρ.asGroupHom m) ↑(ρ.asGroupHom n) := h
  have hi := h'.units_inv_right
  rw [← map_inv (ρ.asGroupHom), ← map_inv (ρ.asGroupHom)] at hi
  change A * ρ m⁻¹ = ρ n⁻¹ * A at hi
  unfold pseudosphericalEndpointOperator
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_sub, sub_mul, h, hi]

/-- Conjugation of an endpoint transports its prescribed operator.

Blueprint: unitary_shimura.pseudospherical_endpoint_relations
-/
theorem mul_pseudosphericalEndpointOperator (ρ : Representation ℂ M V) (m n : M) :
    ρ m * pseudosphericalEndpointOperator ρ n =
      pseudosphericalEndpointOperator ρ ((MulAut.conj m) n) * ρ m := by
  apply pseudosphericalEndpointOperator_semiconj
  rw [← map_mul, ← map_mul]
  congr 1
  change m * n = m * n * m⁻¹ * m
  rw [inv_mul_cancel_right]

private theorem endpointOperator_of_sq_eq_neg_one (ρ : Representation ℂ M V) (m : M)
    (hsq : ρ m * ρ m = -1) : pseudosphericalEndpointOperator ρ m = (1 / 2 : ℂ) • ρ m := by
  have h : ρ m⁻¹ * (ρ m * ρ m) = ρ m := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  rw [hsq, mul_neg, mul_one] at h
  have hi : ρ m⁻¹ = -ρ m := by
    simpa only [neg_neg] using congrArg Neg.neg h
  rw [pseudosphericalEndpointOperator, hi, sub_neg_eq_add, ← two_smul ℂ, smul_smul]
  norm_num

/-- The prescribed operator vanishes at an involutive endpoint and is half
the endpoint action when its square acts as negative identity.

Blueprint: unitary_shimura.pseudospherical_endpoint_relations
-/
theorem pseudosphericalEndpointOperator_zero_or_half_smul
    (ρ : Representation ℂ M V) (m z : M) (hz : ρ z = -1)
    (hsq : m ^ 2 = 1 ∨ m ^ 2 = z)
    (hps : ¬ Module.End.HasEigenvalue (ρ m) (-1 : ℂ)) :
    (ρ m = 1 ∧ pseudosphericalEndpointOperator ρ m = 0) ∨
      (ρ m * ρ m = -1 ∧ pseudosphericalEndpointOperator ρ m = (1 / 2 : ℂ) • ρ m) := by
  rcases hsq with hm | hm
  · have h₁ := (representation_not_hasEigenvalue_neg_one_iff_eq_one ρ m hm).mp hps
    have hi : m⁻¹ = m := inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using hm)
    exact Or.inl ⟨h₁, by simp [pseudosphericalEndpointOperator, hi]⟩
  · have h₁ : ρ m * ρ m = -1 := by rw [← map_mul, ← pow_two, hm, hz]
    exact Or.inr ⟨h₁, endpointOperator_of_sq_eq_neg_one ρ m h₁⟩

end Langlands.RealCoveringGroups
