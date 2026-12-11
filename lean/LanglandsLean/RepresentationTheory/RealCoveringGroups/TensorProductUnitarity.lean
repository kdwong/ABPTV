import LanglandsLean.RepresentationTheory.RealCoveringGroups.InvariantHermitianForms
import Mathlib.Algebra.Lie.Prod
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Unitarizability of external tensor products

The compact product acts through the tensor product of the two compact
actions pulled back along the projections. The product Lie algebra acts
by the sum of the two infinitesimal actions on the respective factors.

The home entry is `unitary_shimura.tensor_product_unitarity`.
-/

noncomputable section

open scoped TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K H L M V W : Type*} [Group K] [Group H]
  [LieRing L] [LieRing M] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

section LieAction

variable {R : Type*} [CommRing R] [Algebra R ℂ] [LieAlgebra R L] [LieAlgebra R M]
  [Module R V] [IsScalarTower R ℂ V] [Module R W] [IsScalarTower R ℂ W]

/-- The infinitesimal action on an external tensor product is the sum of the
two actions on their respective factors.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
def tensorProductLieAction (σ : L →ₗ⁅R⁆ Module.End ℂ V)
    (τ : M →ₗ⁅R⁆ Module.End ℂ W) : L × M →ₗ⁅R⁆ Module.End ℂ (V ⊗[ℂ] W) where
  toFun X := (σ X.1).rTensor W + (τ X.2).lTensor V
  map_add' X Y := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.rTensor_add, LinearMap.lTensor_add]
    abel
  map_smul' r X := by
    simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, map_smul, smul_add]
    exact congrArg₂ (· + ·)
      (LinearMap.map_smul_of_tower (LinearMap.rTensorHom W) r (σ X.1))
      (LinearMap.map_smul_of_tower (LinearMap.lTensorHom V) r (τ X.2))
  map_lie' {X Y} := by
    apply TensorProduct.ext'
    intro v w
    simp only [LieAlgebra.Prod.bracket_apply, LieHom.map_lie,
      LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply,
      LinearMap.add_apply, map_add, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      TensorProduct.sub_tmul, TensorProduct.tmul_sub]
    abel

@[simp]
theorem tensorProductLieAction_tmul (σ : L →ₗ⁅R⁆ Module.End ℂ V)
    (τ : M →ₗ⁅R⁆ Module.End ℂ W) (X : L × M) (v : V) (w : W) :
    tensorProductLieAction σ τ X (v ⊗ₜ[ℂ] w) =
      σ X.1 v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] τ X.2 w :=
  rfl

end LieAction

/-- Pull an algebraic inner product back along an injective linear map. -/
@[instance_reducible]
def pullbackInnerProduct {E F : Type*}
    [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (c : InnerProductSpace.Core ℂ F) (f : E →ₗ[ℂ] F)
    (hf : Function.Injective f) : InnerProductSpace.Core ℂ E where
  inner x y := c.inner (f x) (f y)
  conj_inner_symm x y := c.conj_inner_symm (f x) (f y)
  re_inner_nonneg x := c.re_inner_nonneg (f x)
  add_left x y z := by rw [map_add, c.add_left]
  smul_left x y r := by rw [map_smul, c.smul_left]
  definite x hx := hf ((c.definite (f x) hx).trans (map_zero f).symm)

private theorem tmul_right_injective {w : W} (hw : w ≠ 0) :
    Function.Injective ((TensorProduct.mk ℂ V W).flip w) := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℂ hw
  let p := (TensorProduct.rid ℂ V).toLinearMap.comp (f.lTensor V)
  have h : Function.LeftInverse p ((TensorProduct.mk ℂ V W).flip w) := by
    intro v
    change p (v ⊗ₜ[ℂ] w) = v
    simp [p, hf]
  exact h.injective

theorem complex_tmul_left_injective {v : V} (hv : v ≠ 0) :
    Function.Injective (TensorProduct.mk ℂ V W v) := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℂ hv
  let p := (TensorProduct.lid ℂ W).toLinearMap.comp (f.rTensor W)
  have h : Function.LeftInverse p (TensorProduct.mk ℂ V W v) := by
    intro w
    change p (v ⊗ₜ[ℂ] w) = w
    simp [p, hf]
  exact h.injective

variable [LieAlgebra ℝ L] [LieAlgebra ℝ M]
  [Module ℝ V] [IsScalarTower ℝ ℂ V] [Module ℝ W] [IsScalarTower ℝ ℂ W]

/-- The external tensor product of two nonzero representations is
unitarizable if and only if each factor is unitarizable.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem isUnitarizable_externalTensorProduct_iff [Nontrivial V] [Nontrivial W]
    (ρ : Representation ℂ K V) (π : Representation ℂ H W)
    (σ : L →ₗ⁅ℝ⁆ Module.End ℂ V) (τ : M →ₗ⁅ℝ⁆ Module.End ℂ W) :
    IsUnitarizable (Representation.tprod
      (ρ.comp (MonoidHom.fst K H)) (π.comp (MonoidHom.snd K H)))
      (tensorProductLieAction σ τ) ↔ IsUnitarizable ρ σ ∧ IsUnitarizable π τ := by
  constructor
  · rintro ⟨c, hcK, hcL⟩
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    constructor
    · refine ⟨pullbackInnerProduct c ((TensorProduct.mk ℂ V W).flip w)
        (tmul_right_injective hw), ?_, ?_⟩
      · intro k x y
        change c.inner (ρ k x ⊗ₜ[ℂ] w) (ρ k y ⊗ₜ[ℂ] w) = c.inner (x ⊗ₜ[ℂ] w) (y ⊗ₜ[ℂ] w)
        simpa [MonoidHom.comp_apply] using
          hcK (k, 1) (x ⊗ₜ[ℂ] w) (y ⊗ₜ[ℂ] w)
      · intro X x y
        change c.inner (σ X x ⊗ₜ[ℂ] w) (y ⊗ₜ[ℂ] w) +
          c.inner (x ⊗ₜ[ℂ] w) (σ X y ⊗ₜ[ℂ] w) = 0
        simpa using
          hcL (X, 0) (x ⊗ₜ[ℂ] w) (y ⊗ₜ[ℂ] w)
    · refine ⟨pullbackInnerProduct c (TensorProduct.mk ℂ V W v)
        (complex_tmul_left_injective hv), ?_, ?_⟩
      · intro k x y
        change c.inner (v ⊗ₜ[ℂ] π k x) (v ⊗ₜ[ℂ] π k y) = c.inner (v ⊗ₜ[ℂ] x) (v ⊗ₜ[ℂ] y)
        simpa [MonoidHom.comp_apply] using
          hcK (1, k) (v ⊗ₜ[ℂ] x) (v ⊗ₜ[ℂ] y)
      · intro X x y
        change c.inner (v ⊗ₜ[ℂ] τ X x) (v ⊗ₜ[ℂ] y) +
          c.inner (v ⊗ₜ[ℂ] x) (v ⊗ₜ[ℂ] τ X y) = 0
        simpa using
          hcL (0, X) (v ⊗ₜ[ℂ] x) (v ⊗ₜ[ℂ] y)
  · rintro ⟨⟨cV, hVK, hVL⟩, ⟨cW, hWK, hWL⟩⟩
    let : NormedAddCommGroup V := cV.toNormedAddCommGroup
    let : NormedAddCommGroup W := cW.toNormedAddCommGroup
    let : InnerProductSpace ℂ V := InnerProductSpace.ofCore cV.toCore
    let : InnerProductSpace ℂ W := InnerProductSpace.ofCore cW.toCore
    refine ⟨InnerProductSpace.toCore, ?_, ?_⟩
    · intro k x y
      let R := Representation.tprod
        (ρ.comp (MonoidHom.fst K H)) (π.comp (MonoidHom.snd K H))
      change inner ℂ (R k x) (R k y) = inner ℂ x y
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x₁ x₂ ih₁ ih₂ => simp only [map_add, inner_add_left, ih₁, ih₂]
      | tmul v w =>
        induction y using TensorProduct.induction_on with
        | zero => simp
        | add y₁ y₂ ih₁ ih₂ => simp only [map_add, inner_add_right, ih₁, ih₂]
        | tmul v' w' =>
          simp only [R, Representation.tprod_apply, TensorProduct.map_tmul,
            MonoidHom.comp_apply, TensorProduct.inner_tmul]
          change inner ℂ (ρ k.1 v) (ρ k.1 v') * inner ℂ (π k.2 w) (π k.2 w') =
            inner ℂ v v' * inner ℂ w w'
          rw [show inner ℂ (ρ k.1 v) (ρ k.1 v') = inner ℂ v v' from hVK k.1 v v',
            show inner ℂ (π k.2 w) (π k.2 w') = inner ℂ w w' from hWK k.2 w w']
    · intro X x y
      let d := tensorProductLieAction σ τ X
      change inner ℂ (d x) y + inner ℂ x (d y) = 0
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x₁ x₂ ih₁ ih₂ =>
        simp only [map_add, inner_add_left, add_add_add_comm, ih₁, ih₂, add_zero]
      | tmul v w =>
        induction y using TensorProduct.induction_on with
        | zero => simp
        | add y₁ y₂ ih₁ ih₂ =>
          simp only [map_add, inner_add_right, add_add_add_comm, ih₁, ih₂, add_zero]
        | tmul v' w' =>
          simp only [d, tensorProductLieAction_tmul, inner_add_left, inner_add_right,
            TensorProduct.inner_tmul]
          rw [add_add_add_comm, ← add_mul, ← mul_add,
            show inner ℂ (σ X.1 v) v' + inner ℂ v (σ X.1 v') = 0 from hVL X.1 v v',
            show inner ℂ (τ X.2 w) w' + inner ℂ w (τ X.2 w') = 0 from hWL X.2 w w',
            zero_mul, mul_zero, add_zero]

end Langlands.RealCoveringGroups
