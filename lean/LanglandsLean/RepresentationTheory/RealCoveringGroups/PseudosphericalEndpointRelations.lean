import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootElementSpectral
import Mathlib.Algebra.Group.Semiconj.Units
import Mathlib.Algebra.Lie.Free
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Quotient
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.FinCases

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

/-- The four finite-type Berman relations, indexed by the negative
of the off-diagonal Cartan integer.

Blueprint: unitary_shimura.pseudospherical_endpoint_relations
-/
def compactRankTwoRelator {L : Type*} [LieRing L] (k : Fin 4) (x y : L) : L :=
  match k.val with
  | 0 => ⁅x, y⁆
  | 1 => ⁅x, ⁅x, y⁆⁆ + y
  | 2 => ⁅x, ⁅x, ⁅x, y⁆⁆⁆ + 4 • ⁅x, y⁆
  | _ =>
    let w := ⁅x, ⁅x, y⁆⁆ + y
    ⁅x, ⁅x, w⁆⁆ + 9 • w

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

private theorem lie_lie_of_anticommute (T Y : Module.End ℂ V) (hsq : T * T = -1)
    (hanti : T * Y = -(Y * T)) : ⁅T, ⁅T, Y⁆⁆ = (-4 : ℂ) • Y := by
  have hrev : Y * T = -(T * Y) := by
    simpa only [neg_neg] using (congrArg Neg.neg hanti).symm
  have h₁ : ⁅T, Y⁆ = (2 : ℂ) • (T * Y) := by
    rw [Ring.lie_def, hrev, sub_neg_eq_add, two_smul]
  have h₂ : ⁅T, T * Y⁆ = -(2 : ℂ) • Y := by
    rw [Ring.lie_def, mul_assoc T Y T, hrev, mul_neg, sub_neg_eq_add,
      ← mul_assoc, hsq, neg_mul, one_mul, ← two_smul ℂ, smul_neg, ← neg_smul]
  rw [h₁, lie_smul, h₂, smul_smul]
  norm_num

/-- A signed conjugation relation between endpoints implies the corresponding
finite-type Berman relation for their prescribed operators.

Blueprint: unitary_shimura.pseudospherical_endpoint_relations
-/
theorem compactRankTwoRelator_endpointOperator_eq_zero
    (ρ : Representation ℂ M V) (m n z : M) (k : Fin 4) (hz : ρ z = -1)
    (hsq : m ^ 2 = 1 ∨ m ^ 2 = z)
    (hps : ¬ Module.End.HasEigenvalue (ρ m) (-1 : ℂ))
    (hconj : (MulAut.conj m) n = if Even k.val then n else n⁻¹) :
    compactRankTwoRelator k (pseudosphericalEndpointOperator ρ m)
      (pseudosphericalEndpointOperator ρ n) = 0 := by
  let X := pseudosphericalEndpointOperator ρ m
  let Y := pseudosphericalEndpointOperator ρ n
  have h := mul_pseudosphericalEndpointOperator ρ m n
  rw [hconj] at h
  have hT : (ρ m = 1 ∧ X = 0) ∨ (ρ m * ρ m = -1 ∧ X = (1 / 2 : ℂ) • ρ m) :=
    pseudosphericalEndpointOperator_zero_or_half_smul ρ m z hz hsq hps
  have he (hk : Even k.val) : ⁅X, Y⁆ = 0 := by
    have hc : ρ m * Y = Y * ρ m := by simpa only [if_pos hk, Y] using h
    rcases hT with ⟨_, hx⟩ | ⟨_, hx⟩
    · simp [hx]
    · rw [hx, smul_lie, Ring.lie_def, hc, sub_self, smul_zero]
  have ho (hk : ¬ Even k.val) : ⁅X, ⁅X, Y⁆⁆ = -Y := by
    have hc : ρ m * Y = -(Y * ρ m) := by
      simpa only [if_neg hk, pseudosphericalEndpointOperator_inv, neg_mul, Y] using h
    rcases hT with ⟨h₁, hx⟩ | ⟨h₁, hx⟩
    · rw [h₁, one_mul, mul_one] at hc
      have hy : (2 : ℂ) • Y = 0 := by
        rw [two_smul, add_eq_zero_iff_eq_neg]
        exact hc
      have hy₀ : Y = 0 := (smul_eq_zero.mp hy).resolve_left (by norm_num)
      simp [hx, hy₀]
    · rw [hx, smul_lie, smul_lie, lie_smul, smul_smul,
        lie_lie_of_anticommute _ _ h₁ hc, smul_smul]
      norm_num
  change compactRankTwoRelator k X Y = 0
  fin_cases k
  · exact he (by decide)
  · change ⁅X, ⁅X, Y⁆⁆ + Y = 0
    rw [ho (by decide), neg_add_cancel]
  · change ⁅X, ⁅X, ⁅X, Y⁆⁆⁆ + 4 • ⁅X, Y⁆ = 0
    rw [he (by decide), lie_zero, lie_zero, nsmul_zero, add_zero]
  · change ⁅X, ⁅X, ⁅X, ⁅X, Y⁆⁆ + Y⁆⁆ + 9 • (⁅X, ⁅X, Y⁆⁆ + Y) = 0
    rw [ho (by decide), neg_add_cancel, lie_zero, lie_zero, nsmul_zero, add_zero]

/-- The ideal of the free real Lie algebra generated by the finite-type
Berman relations for the off-diagonal entries.

Blueprint: unitary_shimura.pseudospherical_endpoint_relations
-/
def compactRankTwoIdeal {ι : Type*} (c : ι → ι → Fin 4) :
    LieIdeal ℝ (FreeLieAlgebra ℝ ι) :=
  LieSubmodule.lieSpan ℝ _ (Set.range fun p : {p : ι × ι // p.1 ≠ p.2} ↦
    compactRankTwoRelator (c p.1.1 p.1.2)
      (FreeLieAlgebra.of ℝ p.1.1) (FreeLieAlgebra.of ℝ p.1.2))

private theorem map_compactRankTwoRelator {L L' : Type*}
    [LieRing L] [LieAlgebra ℝ L] [LieRing L'] [LieAlgebra ℝ L']
    (f : L →ₗ⁅ℝ⁆ L') (k : Fin 4) (x y : L) :
    f (compactRankTwoRelator k x y) = compactRankTwoRelator k (f x) (f y) := by
  fin_cases k <;> simp [compactRankTwoRelator, LieHom.map_lie]

local instance : Algebra ℝ (Module.End ℂ V) :=
  Algebra.compHom _ Complex.ofRealHom

/-- Given the Berman presentation on the specified compact generators,
the prescribed endpoint operators extend to a Lie algebra homomorphism
on that compact Lie algebra.

Blueprint: unitary_shimura.pseudospherical_endpoint_relations
-/
theorem exists_lieHom_of_endpoint_relations
    {ι L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (c : ι → ι → Fin 4) (Z : ι → L)
    (e : (FreeLieAlgebra ℝ ι ⧸ compactRankTwoIdeal c) ≃ₗ⁅ℝ⁆ L)
    (he : ∀ i, e (LieSubmodule.Quotient.mk (FreeLieAlgebra.of ℝ i)) = Z i)
    (ρ : Representation ℂ M V) (z : M) (m : ι → M) (hz : ρ z = -1)
    (hsq : ∀ i, m i ^ 2 = 1 ∨ m i ^ 2 = z)
    (hps : ∀ i, ¬ Module.End.HasEigenvalue (ρ (m i)) (-1 : ℂ))
    (hconj : ∀ i j, i ≠ j → (MulAut.conj (m i)) (m j) =
      if Even (c i j).val then m j else (m j)⁻¹) :
    ∃ D : L →ₗ⁅ℝ⁆ Module.End ℂ V, ∀ i, D (Z i) = pseudosphericalEndpointOperator ρ (m i) := by
  let X (i : ι) := pseudosphericalEndpointOperator ρ (m i)
  let F : FreeLieAlgebra ℝ ι →ₗ⁅ℝ⁆ Module.End ℂ V := FreeLieAlgebra.lift ℝ X
  have hF (i : ι) : F (FreeLieAlgebra.of ℝ i) = X i :=
    FreeLieAlgebra.lift_of_apply X i
  let J := compactRankTwoIdeal c
  have hJ : J ≤ F.ker := by
    apply LieSubmodule.lieSpan_le.mpr
    rintro _ ⟨⟨⟨i, j⟩, hij⟩, rfl⟩
    apply LieHom.mem_ker.mpr
    rw [map_compactRankTwoRelator, hF, hF]
    exact compactRankTwoRelator_endpointOperator_eq_zero ρ (m i) (m j) z (c i j) hz
      (hsq i) (hps i) (hconj i j hij)
  let Fq : (FreeLieAlgebra ℝ ι ⧸ J) →ₗ⁅ℝ⁆ Module.End ℂ V :=
    { J.toSubmodule.liftQ F.toLinearMap hJ with
      map_lie' := by
        intro x y
        induction x using Submodule.Quotient.induction_on with
        | _ x =>
          induction y using Submodule.Quotient.induction_on with
          | _ y => exact F.map_lie x y }
  refine ⟨Fq.comp e.symm.toLieHom, fun i ↦ ?_⟩
  change Fq (e.symm (Z i)) = X i
  rw [← he i, e.symm_apply_apply]
  exact hF i

end Langlands.RealCoveringGroups
