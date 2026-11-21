import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexEnvelopingAdjoint
import LanglandsLean.RepresentationTheory.RealCoveringGroups.HarishChandraModules
import LanglandsLean.RepresentationTheory.RealCoveringGroups.InfinitesimalCharacters
import LanglandsLean.RepresentationTheory.RealCoveringGroups.InvariantHermitianForms

/-! # Invariant Hermitian pairings and the adjoint infinitesimal character -/

noncomputable section

open UniversalEnvelopingAlgebra
open scoped TensorProduct ComplexConjugate

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable (L : Type*) [LieRing L] [LieAlgebra ℝ L]

local notation "𝔤" => ℂ ⊗[ℝ] L
local notation "U" => UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] L)
local notation "Z" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] L))

private theorem complexEnvelopingAdjoint_central (z : Z) :
    complexEnvelopingAdjoint L (z : U) ∈ Z := by
  apply Subalgebra.mem_center_iff.mpr
  intro x
  have hz := (Subalgebra.mem_center_iff.mp z.property) (complexEnvelopingAdjoint L x)
  have h := congrArg (complexEnvelopingAdjoint L) hz
  simpa only [complexEnvelopingAdjoint_mul, complexEnvelopingAdjoint_involutive] using h.symm

/-- The enveloping adjoint preserves the center. Its restriction is
a ring automorphism because the center is commutative.

Blueprint: unitary_shimura.enveloping_hermitian_adjoint
-/
def complexEnvelopingCenterAdjoint : Z →+* Z where
  toFun z := ⟨complexEnvelopingAdjoint L (z : U), complexEnvelopingAdjoint_central L z⟩
  map_zero' := by
    apply Subtype.ext
    change complexEnvelopingAdjoint L 0 = 0
    simpa only [map_zero] using complexEnvelopingAdjoint_algebraMap L (0 : ℂ)
  map_one' := by
    apply Subtype.ext
    change complexEnvelopingAdjoint L 1 = 1
    simpa only [map_one] using complexEnvelopingAdjoint_algebraMap L (1 : ℂ)
  map_add' z w := Subtype.ext (complexEnvelopingAdjoint_add L (z : U) (w : U))
  map_mul' z w := by
    apply Subtype.ext
    change complexEnvelopingAdjoint L ((z : U) * (w : U)) =
      complexEnvelopingAdjoint L (z : U) * complexEnvelopingAdjoint L (w : U)
    rw [complexEnvelopingAdjoint_mul]
    exact (Subalgebra.mem_center_iff.mp (complexEnvelopingAdjoint_central L z)) _

@[simp] theorem complexEnvelopingCenterAdjoint_coe (z : Z) :
    (complexEnvelopingCenterAdjoint L z : U) = complexEnvelopingAdjoint L (z : U) := rfl

@[simp] theorem complexEnvelopingCenterAdjoint_algebraMap (c : ℂ) :
    complexEnvelopingCenterAdjoint L (algebraMap ℂ Z c) = algebraMap ℂ Z (conj c) :=
  Subtype.ext (complexEnvelopingAdjoint_algebraMap L c)

@[simp] theorem complexEnvelopingCenterAdjoint_involutive (z : Z) :
    complexEnvelopingCenterAdjoint L (complexEnvelopingCenterAdjoint L z) = z :=
  Subtype.ext (complexEnvelopingAdjoint_involutive L (z : U))

/-- The adjoint character is the conjugate of the given character
evaluated at the adjoint of the central element.

Blueprint: unitary_shimura.enveloping_hermitian_adjoint
-/
def adjointInfinitesimalCharacter (χ : Z →ₐ[ℂ] ℂ) : Z →ₐ[ℂ] ℂ where
  __ := (starRingEnd ℂ).comp (χ.toRingHom.comp (complexEnvelopingCenterAdjoint L))
  commutes' c := by
    change conj (χ (complexEnvelopingCenterAdjoint L (algebraMap ℂ Z c))) = c
    rw [complexEnvelopingCenterAdjoint_algebraMap, AlgHom.commutes]
    exact Complex.conj_conj c

@[simp] theorem adjointInfinitesimalCharacter_apply (χ : Z →ₐ[ℂ] ℂ) (z : Z) :
    adjointInfinitesimalCharacter L χ z = conj (χ (complexEnvelopingCenterAdjoint L z)) := rfl

@[simp] theorem adjointInfinitesimalCharacter_involutive (χ : Z →ₐ[ℂ] ℂ) :
    adjointInfinitesimalCharacter L (adjointInfinitesimalCharacter L χ) = χ := by
  ext z
  simp only [adjointInfinitesimalCharacter_apply, complexEnvelopingCenterAdjoint_involutive,
    Complex.conj_conj]

section Pairing

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

set_option backward.isDefEq.respectTransparency false in
/-- Infinitesimal invariance on the real Lie algebra extends to
adjointness for the two enveloping-algebra actions.

Blueprint: unitary_shimura.enveloping_hermitian_adjoint
-/
theorem sesquilinearPairing_envelopingAdjoint
    (d : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (e : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ W)
    (b : V →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ)
    (h : ∀ (X : L) (v : V) (w : W),
      b (d (1 ⊗ₜ[ℝ] X) v) w + b v (e (1 ⊗ₜ[ℝ] X) w) = 0)
    (u : U) (v : V) (w : W) :
    b ((UniversalEnvelopingAlgebra.lift (A := Module.End ℂ V) ℂ d) u v) w =
      b v ((UniversalEnvelopingAlgebra.lift (A := Module.End ℂ W) ℂ e)
        (complexEnvelopingAdjoint L u) w) := by
  have hgen (z : 𝔤) (v : V) (w : W) :
      b (d z v) w = b v (e (-complexificationConjugation L z) w) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul c X =>
        have hreal : b (d (1 ⊗ₜ[ℝ] X) v) w = -b v (e (1 ⊗ₜ[ℝ] X) w) :=
          eq_neg_iff_add_eq_zero.mpr (h X v w)
        have ht : c ⊗ₜ[ℝ] X = c • (1 ⊗ₜ[ℝ] X) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [ht, complexificationConjugation_smul, complexificationConjugation_tmul]
        simp only [map_one, map_smul, LinearMap.smul_apply, map_smulₛₗ, map_neg,
          LinearMap.neg_apply, hreal, smul_neg]
    | add x y hx hy =>
        simp only [map_add, LinearMap.add_apply, neg_add, hx, hy]
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι generalizing v w with
  | ι z =>
      rw [complexEnvelopingAdjoint_ι, ← map_neg, UniversalEnvelopingAlgebra.lift_ι_apply,
        UniversalEnvelopingAlgebra.lift_ι_apply]
      exact hgen z v w
  | algebraMap c =>
      rw [complexEnvelopingAdjoint_algebraMap, AlgHom.commutes, AlgHom.commutes]
      change b (c • v) w = b v (conj c • w)
      rw [map_smulₛₗ, LinearMap.smul_apply, map_smul]
  | add u t hu ht =>
      simp only [complexEnvelopingAdjoint_add, map_add, LinearMap.add_apply, hu, ht]
  | mul u t hu ht =>
      rw [complexEnvelopingAdjoint_mul, map_mul, map_mul,
        Module.End.mul_apply, Module.End.mul_apply, hu, ht]

set_option backward.isDefEq.respectTransparency false in
/-- A nonzero invariant pairing identifies the infinitesimal
characters of the two representations under the adjoint involution.

Blueprint: unitary_shimura.enveloping_hermitian_adjoint
-/
theorem infinitesimalCharacter_eq_adjoint_of_invariantPairing
    (d : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (e : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ W)
    (b : V →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ)
    (h : ∀ (X : L) (v : V) (w : W),
      b (d (1 ⊗ₜ[ℝ] X) v) w + b v (e (1 ⊗ₜ[ℝ] X) w) = 0)
    (hn : ∃ v w, b v w ≠ 0)
    (χ ψ : Z →ₐ[ℂ] ℂ) (hχ : HasInfinitesimalCharacter d χ)
    (hψ : HasInfinitesimalCharacter e ψ) :
    ψ = adjointInfinitesimalCharacter L χ := by
  obtain ⟨v, w, hne⟩ := hn
  ext z
  let z' := complexEnvelopingCenterAdjoint L z
  have hz : complexEnvelopingAdjoint L (z' : U) = (z : U) :=
    complexEnvelopingAdjoint_involutive L (z : U)
  have hp := sesquilinearPairing_envelopingAdjoint L d e b h (z' : U) v w
  rw [hz, hχ z' v, hψ z w, map_smulₛₗ, LinearMap.smul_apply, map_smul] at hp
  exact (mul_right_cancel₀ hne hp).symm

end Pairing

set_option backward.isDefEq.respectTransparency false in
/-- Every infinitesimal character of a nonzero unitarizable module
is fixed by the adjoint involution.

Blueprint: unitary_shimura.enveloping_hermitian_adjoint
-/
theorem infinitesimalCharacter_eq_adjoint_of_unitarizable
    {K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
    [Module ℝ V] [IsScalarTower ℝ ℂ V] [Nontrivial V]
    (ρ : Representation ℂ K V) (d : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hU : IsUnitarizable ρ (realLieAction d))
    (χ : Z →ₐ[ℂ] ℂ) (hχ : HasInfinitesimalCharacter d χ) :
    χ = adjointInfinitesimalCharacter L χ := by
  obtain ⟨b, hb, hpos⟩ := (isUnitarizable_iff ρ (realLieAction d)).mp hU
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hvv : b v v ≠ 0 := fun hz ↦ (ne_of_gt (hpos v hv)) (congrArg Complex.re hz)
  exact infinitesimalCharacter_eq_adjoint_of_invariantPairing L d d b
    (fun X v w ↦ hb.2.2 X v w) ⟨v, v, hvv⟩ χ χ hχ hχ

end Langlands.RealCoveringGroups
