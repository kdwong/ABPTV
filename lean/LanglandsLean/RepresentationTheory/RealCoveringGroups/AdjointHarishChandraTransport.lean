import LanglandsLean.RepresentationTheory.RealCoveringGroups.EnvelopingHermitianInfinitesimalCharacter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexCartanRootSpaces
import TauCeti.Algebra.Lie.UniversalEnveloping.Functoriality

/-! # The adjoint and the opposite triangular projection -/

noncomputable section

open UniversalEnvelopingAlgebra
open scoped TensorProduct ComplexConjugate

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "𝔤(" L ")" => ℂ ⊗[ℝ] L
local notation "U(" L ")" => UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] L)
local notation "Z(" L ")" => Subalgebra.center ℂ (U(L))

section Algebra

variable (L : Type*) [LieRing L] [LieAlgebra ℝ L]

@[simp] theorem complexEnvelopingAdjoint_zero : complexEnvelopingAdjoint L (0 : U(L)) = 0 := by
  simpa only [map_zero] using complexEnvelopingAdjoint_algebraMap L (0 : ℂ)

@[simp] theorem complexEnvelopingAdjoint_one : complexEnvelopingAdjoint L (1 : U(L)) = 1 := by
  simpa only [map_one] using complexEnvelopingAdjoint_algebraMap L (1 : ℂ)

@[simp] theorem complexEnvelopingAdjoint_sub (x y : U(L)) :
    complexEnvelopingAdjoint L (x - y) =
      complexEnvelopingAdjoint L x - complexEnvelopingAdjoint L y := by
  simp only [sub_eq_add_neg, complexEnvelopingAdjoint_add, complexEnvelopingAdjoint_neg]

theorem complexEnvelopingAdjoint_smul (c : ℂ) (u : U(L)) :
    complexEnvelopingAdjoint L (c • u) = conj c • complexEnvelopingAdjoint L u := by
  rw [Algebra.smul_def, complexEnvelopingAdjoint_mul, complexEnvelopingAdjoint_algebraMap,
    ← Algebra.commutes, ← Algebra.smul_def]

/-- The adjoint reverses the side of the enveloping span generated
by a conjugation-stable Lie subalgebra.

Blueprint: unitary_shimura.enveloping_hermitian_adjoint
-/
theorem complexEnvelopingAdjoint_mem_rightSpan_of_mem_leftSpan
    (n : LieSubalgebra ℂ (𝔤(L)))
    (hn : ∀ x ∈ n, complexificationConjugation L x ∈ n)
    {u : U(L)}
    (hu : u ∈ Submodule.span ℂ {a : U(L) | ∃ (X : n) (v : U(L)), a = ι ℂ (X : 𝔤(L)) * v}) :
    complexEnvelopingAdjoint L u ∈
      Submodule.span ℂ {a : U(L) | ∃ (X : n) (v : U(L)), a = v * ι ℂ (X : 𝔤(L))} := by
  let S := Submodule.span ℂ {a : U(L) | ∃ (X : n) (v : U(L)), a = v * ι ℂ (X : 𝔤(L))}
  refine Submodule.span_induction (p := fun x _ ↦ complexEnvelopingAdjoint L x ∈ S)
    ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨X, v, rfl⟩
    rw [complexEnvelopingAdjoint_mul, complexEnvelopingAdjoint_ι]
    apply Submodule.subset_span
    exact ⟨⟨-complexificationConjugation L (X : 𝔤(L)),
      n.toSubmodule.neg_mem (hn _ X.property)⟩, complexEnvelopingAdjoint L v,
      by rw [map_neg]⟩
  · rw [complexEnvelopingAdjoint_zero]
    exact S.zero_mem
  · intro x y _ _ hx hy
    rw [complexEnvelopingAdjoint_add]
    exact S.add_mem hx hy
  · intro c x _ hx
    rw [complexEnvelopingAdjoint_smul]
    exact S.smul_mem _ hx

end Algebra

section RealMap

variable {A L : Type*} [LieRing A] [LieAlgebra ℝ A] [LieRing L] [LieAlgebra ℝ L]

theorem complexificationConjugation_complexificationLieHom
    (f : A →ₗ⁅ℝ⁆ L) (x : 𝔤(A)) :
    complexificationConjugation L (complexificationLieHom f x) =
      complexificationLieHom f (complexificationConjugation A x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c x => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Adjoint commutes with the enveloping map of a scalar-extended
real Lie homomorphism.

Blueprint: unitary_shimura.enveloping_hermitian_adjoint
-/
theorem complexEnvelopingAdjoint_envelopingMap
    (f : A →ₗ⁅ℝ⁆ L) (u : U(A)) :
    complexEnvelopingAdjoint L (TauCeti.UniversalEnvelopingAlgebra.map ℂ
      (complexificationLieHom f) u) =
      TauCeti.UniversalEnvelopingAlgebra.map ℂ (complexificationLieHom f)
        (complexEnvelopingAdjoint A u) := by
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | ι z =>
      rw [TauCeti.UniversalEnvelopingAlgebra.map_ι, complexEnvelopingAdjoint_ι,
        complexEnvelopingAdjoint_ι, map_neg, TauCeti.UniversalEnvelopingAlgebra.map_ι,
        complexificationConjugation_complexificationLieHom]
  | algebraMap c =>
      simp only [AlgHom.commutes, complexEnvelopingAdjoint_algebraMap]
  | add x y hx hy => simp only [map_add, complexEnvelopingAdjoint_add, hx, hy]
  | mul x y hx hy => simp only [map_mul, complexEnvelopingAdjoint_mul, hx, hy]

end RealMap

section Cartan

variable (A L : Type*) [LieRing A] [LieAlgebra ℝ A] [LieRing L] [LieAlgebra ℝ L]

/-- For a Cartan Lie character, the adjoint character is obtained by
negating after conjugating the argument and the value.

Blueprint: unitary_shimura.enveloping_hermitian_adjoint
-/
def adjointCartanLieCharacter (χ : 𝔤(A) →ₗ⁅ℂ⁆ ℂ) : 𝔤(A) →ₗ⁅ℂ⁆ ℂ where
  toFun x := -conj (χ (complexificationConjugation A x))
  map_add' x y := by simp only [map_add, neg_add]
  map_smul' c x := by
    simp only [RingHom.id_apply, complexificationConjugation_smul, map_smul, smul_eq_mul,
      map_mul, Complex.conj_conj, mul_neg]
  map_lie' := by
    intro x y
    have hz : χ (complexificationConjugation A ⁅x, y⁆) = 0 := by
      rw [(complexificationConjugation A).map_lie, χ.map_lie]
      rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self]
    change -conj (χ (complexificationConjugation A ⁅x, y⁆)) =
      ⁅-conj (χ (complexificationConjugation A x)), -conj (χ (complexificationConjugation A y))⁆
    rw [hz, map_zero, neg_zero, LieRing.of_associative_ring_bracket, mul_comm, sub_self]

@[simp] theorem adjointCartanLieCharacter_one_tmul (χ : 𝔤(A) →ₗ⁅ℂ⁆ ℂ) (x : A) :
    adjointCartanLieCharacter A χ (1 ⊗ₜ[ℝ] x) = -conj (χ (1 ⊗ₜ[ℝ] x)) := by
  change -conj (χ (complexificationConjugation A (1 ⊗ₜ[ℝ] x))) = _
  rw [complexificationConjugation_tmul, map_one]

theorem lift_adjointCartanLieCharacter (χ : 𝔤(A) →ₗ⁅ℂ⁆ ℂ) (u : U(A)) :
    UniversalEnvelopingAlgebra.lift ℂ (adjointCartanLieCharacter A χ) u =
      conj (UniversalEnvelopingAlgebra.lift ℂ χ (complexEnvelopingAdjoint A u)) := by
  induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
  | ι z =>
      rw [complexEnvelopingAdjoint_ι, map_neg, map_neg, UniversalEnvelopingAlgebra.lift_ι_apply,
        UniversalEnvelopingAlgebra.lift_ι_apply]
      rfl
  | algebraMap c =>
      simp only [AlgHom.commutes, complexEnvelopingAdjoint_algebraMap, Algebra.algebraMap_self,
        RingHom.id_apply, Complex.conj_conj]
  | add x y hx hy => simp only [map_add, complexEnvelopingAdjoint_add, hx, hy]
  | mul x y hx hy => simp only [map_mul, complexEnvelopingAdjoint_mul, hx, hy, mul_comm]

/-- Applying the adjoint on the center and on the Cartan enveloping
algebra preserves complex algebra homomorphisms between them.

Blueprint: unitary_shimura.enveloping_hermitian_adjoint
-/
def adjointEnvelopingProjection (p : Z(L) →ₐ[ℂ] U(A)) : Z(L) →ₐ[ℂ] U(A) where
  toFun z := complexEnvelopingAdjoint A (p (complexEnvelopingCenterAdjoint L z))
  map_zero' := by simp only [map_zero, complexEnvelopingAdjoint_zero]
  map_one' := by simp only [map_one, complexEnvelopingAdjoint_one]
  map_add' z w := by simp only [map_add, complexEnvelopingAdjoint_add]
  map_mul' z w := by
    simpa only [map_mul, complexEnvelopingAdjoint_mul] using
      congrArg (fun u : Z(L) ↦ complexEnvelopingAdjoint A (p u))
        (mul_comm (complexEnvelopingCenterAdjoint L z) (complexEnvelopingCenterAdjoint L w))
  commutes' c := by
    rw [complexEnvelopingCenterAdjoint_algebraMap, AlgHom.commutes,
      complexEnvelopingAdjoint_algebraMap, Complex.conj_conj]

/-- The adjoint of a projection satisfying a positive-left congruence
satisfies the corresponding positive-right congruence.

Blueprint: unitary_shimura.enveloping_hermitian_adjoint
-/
theorem adjointEnvelopingProjection_right_congruence
    (f : A →ₗ⁅ℝ⁆ L) (n : LieSubalgebra ℂ (𝔤(L)))
    (hn : ∀ x ∈ n, complexificationConjugation L x ∈ n)
    (p : Z(L) →ₐ[ℂ] U(A))
    (hp : ∀ z : Z(L), (z : U(L)) -
      TauCeti.UniversalEnvelopingAlgebra.map ℂ (complexificationLieHom f) (p z) ∈
        Submodule.span ℂ {a : U(L) | ∃ (X : n) (v : U(L)), a = ι ℂ (X : 𝔤(L)) * v})
    (z : Z(L)) :
    (z : U(L)) - TauCeti.UniversalEnvelopingAlgebra.map ℂ (complexificationLieHom f)
      (adjointEnvelopingProjection A L p z) ∈
        Submodule.span ℂ {a : U(L) | ∃ (X : n) (v : U(L)), a = v * ι ℂ (X : 𝔤(L))} := by
  have h := complexEnvelopingAdjoint_mem_rightSpan_of_mem_leftSpan L n hn
    (hp (complexEnvelopingCenterAdjoint L z))
  rw [complexEnvelopingAdjoint_sub, complexEnvelopingCenterAdjoint_coe,
    complexEnvelopingAdjoint_involutive, complexEnvelopingAdjoint_envelopingMap] at h
  exact h

/-- Evaluating the adjoint projection at the adjoint Cartan character
is the adjoint of the original infinitesimal character.

Blueprint: unitary_shimura.enveloping_hermitian_adjoint
-/
theorem adjointInfinitesimalCharacter_eq_lift_adjointProjection
    (p : Z(L) →ₐ[ℂ] U(A)) (χ : 𝔤(A) →ₗ⁅ℂ⁆ ℂ) :
    adjointInfinitesimalCharacter L ((UniversalEnvelopingAlgebra.lift ℂ χ).comp p) =
      (UniversalEnvelopingAlgebra.lift ℂ (adjointCartanLieCharacter A χ)).comp
        (adjointEnvelopingProjection A L p) := by
  ext z
  change conj (UniversalEnvelopingAlgebra.lift ℂ χ (p (complexEnvelopingCenterAdjoint L z))) =
    UniversalEnvelopingAlgebra.lift ℂ (adjointCartanLieCharacter A χ)
      (complexEnvelopingAdjoint A (p (complexEnvelopingCenterAdjoint L z)))
  rw [lift_adjointCartanLieCharacter, complexEnvelopingAdjoint_involutive]

end Cartan

end Langlands.RealCoveringGroups
