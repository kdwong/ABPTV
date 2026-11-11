import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedPrincipalSeries
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoinducedTransitivity

/-!
# Normalization in induction in stages

Evaluation at the intermediate identity moves the intermediate scalar
character to the original inducing representation. For split groups the
half-sum of positive roots is additive over the Levi and complementary roots.
`Multiplicative` writes the additive logarithmic parameter space multiplicatively.
-/

noncomputable section

open scoped Classical

namespace Langlands.RealCoveringGroups

open Representation

variable {B P G V : Type*} [Group B] [Group P] [Group G] [AddCommGroup V] [Module ℂ V]

/-- Twisting a representation by a character multiplies the action of each
group element by the value of the character at that element.

Blueprint: unitary_shimura.normalized_induction_stages
-/
def scalarCharacterTwist {Q : Type*} [Group Q] (χ : Q →* ℂˣ) (σ : Representation ℂ Q V) :
    Representation ℂ Q V where
  toFun q := (χ q : ℂ) • σ q
  map_one' := by simp
  map_mul' p q := by rw [χ.map_mul, Units.val_mul, σ.map_mul, smul_mul_smul_comm]

variable (φ : B →* P) (ψ : P →* G) (χ : P →* ℂˣ) (σ : Representation ℂ B V)

/-- Induction in stages with an intermediate character is coinduction from
the original subgroup with the restricted character in the inducing action.

Blueprint: unitary_shimura.normalized_induction_stages
-/
def coinducedTwistedTransitivity :
    (coind ψ (scalarCharacterTwist χ (coind φ σ))).Equiv
      (coind (ψ.comp φ) (scalarCharacterTwist (χ.comp φ) σ)) := by
  let e : coindV ψ (scalarCharacterTwist χ (coind φ σ)) ≃ₗ[ℂ]
      coindV (ψ.comp φ) (scalarCharacterTwist (χ.comp φ) σ) := {
    toFun := fun F ↦ ⟨fun g ↦ (F.val g).val 1, by
      intro b g
      have h := congrArg (fun f : coindV φ σ ↦ f.val 1) (F.property (φ b) g)
      change (F.val (ψ (φ b) * g)).val 1 = (χ (φ b) : ℂ) • (F.val g).val (1 * φ b) at h
      rw [one_mul] at h
      exact h.trans (congrArg ((χ (φ b) : ℂ) • ·) (by
        simpa only [mul_one] using (F.val g).property b 1))⟩
    invFun := fun f ↦ ⟨fun g ↦ ⟨fun p ↦ (↑((χ p)⁻¹) : ℂ) • f.val (ψ p * g), by
      intro b p
      have hf := f.property b (ψ p * g)
      change f.val (ψ (φ b) * (ψ p * g)) =
        (χ (φ b) : ℂ) • σ b (f.val (ψ p * g)) at hf
      change (↑((χ (φ b * p))⁻¹) : ℂ) • f.val (ψ (φ b * p) * g) =
        σ b ((↑((χ p)⁻¹) : ℂ) • f.val (ψ p * g))
      rw [ψ.map_mul, mul_assoc, hf, map_smul, χ.map_mul, mul_inv_rev, Units.val_mul,
        smul_smul, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]⟩, by
      intro p g
      apply Subtype.ext
      funext q
      change (↑((χ q)⁻¹) : ℂ) • f.val (ψ q * (ψ p * g)) =
        (χ p : ℂ) • ((↑((χ (q * p))⁻¹) : ℂ) • f.val (ψ (q * p) * g))
      have hχ : χ p * ((χ p)⁻¹ * (χ q)⁻¹) = (χ q)⁻¹ := by
        rw [← mul_assoc, mul_inv_cancel, one_mul]
      rw [ψ.map_mul, mul_assoc, χ.map_mul, mul_inv_rev, smul_smul,
        ← Units.val_mul, hχ]⟩
    left_inv := by
      intro F
      apply Subtype.ext
      funext g
      apply Subtype.ext
      funext p
      have h := congrArg (fun f : coindV φ σ ↦ f.val 1) (F.property p g)
      change (F.val (ψ p * g)).val 1 = (χ p : ℂ) • (F.val g).val (1 * p) at h
      change (↑((χ p)⁻¹) : ℂ) • (F.val (ψ p * g)).val 1 = (F.val g).val p
      rw [h, one_mul, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
    right_inv := by
      intro f
      apply Subtype.ext
      funext g
      change (↑((χ 1)⁻¹) : ℂ) • f.val (ψ 1 * g) = f.val g
      simp
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  exact Representation.Equiv.mk e (fun _ ↦ rfl)

/-- The isomorphism evaluates at the intermediate identity.

Blueprint: unitary_shimura.normalized_induction_stages
-/
@[simp] theorem coinducedTwistedTransitivity_apply
    (F : coindV ψ (scalarCharacterTwist χ (coind φ σ))) (g : G) :
    (coinducedTwistedTransitivity φ ψ χ σ F).val g = (F.val g).val 1 := rfl

variable {A M : Type*} [AddCommGroup A] [Module ℝ A] [Group M]

/-- The exponential of a linear functional on the split logarithm is a
character of the original group.

Blueprint: unitary_shimura.normalized_induction_stages
-/
def splitExponentialCharacter (logA : P →* Multiplicative A) (η : A →ₗ[ℝ] ℂ) : P →* ℂˣ :=
  (Complex.expMonoidHom.comp (η.toAddMonoidHom.toMultiplicative.comp logA)).toHomUnits

/-- When the positive roots split into the positive Levi roots and the
positive roots of the unipotent radical, the two normalizing factors
multiply to the original one. The split logarithm is restricted from `P`.

Blueprint: unitary_shimura.normalized_induction_stages
-/
theorem normalizedInducingRepresentation_union (m : B →* M) (logA : P →* Multiplicative A)
    (δ : Representation ℂ M V) (s t : Finset (A →ₗ[ℝ] ℝ)) (hst : Disjoint s t)
    (ν : A →ₗ[ℝ] ℂ) :
    normalizedInducingRepresentation m (logA.comp φ) δ (s ∪ t) ν =
      scalarCharacterTwist
        ((splitExponentialCharacter logA ((1 / 2 : ℝ) •
          (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ t, α))).comp φ)
        (normalizedInducingRepresentation m (logA.comp φ) δ s ν) := by
  ext b v
  change Complex.exp ((ν + (1 / 2 : ℝ) •
      (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ s ∪ t, α)) ((logA (φ b)).toAdd)) • δ (m b) v = _
  have hsum : (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ s ∪ t, α) =
      (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ s, α) +
        (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ t, α) := by
    rw [Finset.sum_union hst, LinearMap.comp_add]
  rw [hsum, smul_add, ← add_assoc, LinearMap.add_apply, Complex.exp_add, mul_comm, mul_smul]
  rfl

/-- The normalized equivariant functions for the union of positive roots
are obtained by inducing in stages with the complementary half-sum on the
intermediate group. The inclusion maps and the split logarithm are supplied.

Blueprint: unitary_shimura.normalized_induction_stages
-/
def normalizedInductionStages (m : B →* M) (logA : P →* Multiplicative A)
    (δ : Representation ℂ M V) (s t : Finset (A →ₗ[ℝ] ℝ)) (hst : Disjoint s t)
    (ν : A →ₗ[ℝ] ℂ) :
    let χ := splitExponentialCharacter logA ((1 / 2 : ℝ) •
      (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ t, α))
    Representation.Equiv
      (coind ψ (scalarCharacterTwist χ
        (coind φ (normalizedInducingRepresentation m (logA.comp φ) δ s ν))))
      (coind (ψ.comp φ) (normalizedInducingRepresentation m (logA.comp φ) δ (s ∪ t) ν)) := by
  dsimp only
  rw [normalizedInducingRepresentation_union φ m logA δ s t hst ν]
  exact coinducedTwistedTransitivity φ ψ _ _

end Langlands.RealCoveringGroups
