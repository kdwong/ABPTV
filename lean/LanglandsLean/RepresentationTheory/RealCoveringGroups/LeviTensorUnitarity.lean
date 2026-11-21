import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteIndexUnitarity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.InvariantFormEquivalence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TensorProductUnitarity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitCentralCharacterUnitarity

/-! # Unitarizability of a factor tensor in a finite-index restriction -/

noncomputable section

open scoped TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K P L M V W : Type*} [Group K] [Group P]
  [LieRing L] [LieAlgebra ℝ L] [LieRing M] [LieAlgebra ℝ M]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

local instance leviTensorUnitarityModuleReal (T : Type*) [AddCommGroup T] [Module ℂ T] :
    Module ℝ T :=
  Module.restrictScalars ℝ ℂ T

local instance leviTensorUnitarityScalarTower (T : Type*) [AddCommGroup T] [Module ℂ T] :
    IsScalarTower ℝ ℂ T :=
  IsScalarTower.restrictScalars ℝ ℂ T

set_option backward.isDefEq.respectTransparency false in
/-- A nonzero joint embedding after pulling back a finite-index restriction
tests unitarizability on the embedded module. The compact and infinitesimal
maps onto the restricted acting objects are surjective.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem isUnitarizable_iff_of_finiteIndex_pullback_embedding
    [Nontrivial V] [Nontrivial W]
    (H : Subgroup K) [H.FiniteIndex]
    (ρ : Representation ℂ K V) (d : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (adj : K → L →ₗ[ℝ] L)
    (hcov : ∀ k X v, ρ k (d X v) =
      d (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℝ] ℂ) (adj k) X) (ρ k v))
    (hirr : ∀ S : Submodule ℂ V, (∀ k v, v ∈ S → ρ k v ∈ S) →
      (∀ X v, v ∈ S → realLieAction d X v ∈ S) → S = ⊥ ∨ S = ⊤)
    (p : P →* H) (hp : Function.Surjective p) (r : M →ₗ⁅ℝ⁆ L)
    (hr : Function.Surjective r) (π : Representation ℂ P W) (τ : M →ₗ⁅ℝ⁆ Module.End ℂ W)
    (j : π.IntertwiningMap ((ρ.comp H.subtype).comp p)) (hj : Function.Injective j)
    (hjL : ∀ X w, j (τ X w) = realLieAction d (r X) (j w)) :
    IsUnitarizable ρ (realLieAction d) ↔ IsUnitarizable π τ := by
  let S := j.toLinearMap.range
  let e : W ≃ₗ[ℂ] S := LinearEquiv.ofInjective j.toLinearMap hj
  have he (w : W) : (e w : V) = j w := rfl
  let : Nontrivial S := e.injective.nontrivial
  have hK (k : H) (v : V) (hv : v ∈ S) : ρ k v ∈ S := by
    obtain ⟨k', rfl⟩ := hp k
    obtain ⟨w, rfl⟩ := hv
    exact ⟨π k' w, j.isIntertwining _ _ k' w⟩
  have hL (X : L) (v : V) (hv : v ∈ S) : realLieAction d X v ∈ S := by
    obtain ⟨X', rfl⟩ := hr X
    obtain ⟨w, rfl⟩ := hv
    exact ⟨τ X' w, hjL X' w⟩
  let ρS : Representation ℂ H S :=
    { toFun := fun k ↦ ((ρ k).comp S.subtype).codRestrict S (fun v ↦ hK k v v.property)
      map_one' := by ext v; exact congrArg (fun a : Module.End ℂ V ↦ a v) ρ.map_one
      map_mul' := fun k k' ↦ by
        ext v
        exact congrArg (fun a : Module.End ℂ V ↦ a v) (ρ.map_mul (k : K) k') }
  let dS : L →ₗ⁅ℝ⁆ Module.End ℂ S :=
    { toFun := fun X ↦ ((realLieAction d X).comp S.subtype).codRestrict S
          (fun v ↦ hL X v v.property)
      map_add' := fun X Y ↦ by
        ext v
        exact congrArg (fun a : Module.End ℂ V ↦ a v) ((realLieAction d).map_add X Y)
      map_smul' := fun c X ↦ by
        ext v
        exact congrArg (fun a : Module.End ℂ V ↦ a v) ((realLieAction d).map_smul c X)
      map_lie' := fun {X Y} ↦ by
        ext v
        exact congrArg (fun a : Module.End ℂ V ↦ a v) ((realLieAction d).map_lie X Y) }
  let E : Representation.Equiv π (ρS.comp p) :=
    .mk e (fun k ↦ LinearMap.ext fun w ↦ Subtype.ext (j.isIntertwining _ _ k w))
  have hE (X : M) (w : W) : E (τ X w) = (dS.comp r) X (E w) :=
    Subtype.ext (hjL X w)
  exact (isUnitarizable_iff_of_finiteIndex_invariant_subspace H ρ d adj hcov hirr
    S ρS dS (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).trans
    ((isUnitarizable_comp_iff_of_surjective p hp ρS dS).symm.trans
      ((isUnitarizable_comp_lieHom_iff_of_surjective r hr (ρS.comp p) dS).symm.trans
        (isUnitarizable_iff_of_intertwining_equiv E hE).symm))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- A factor tensor embedded in a finite-index pullback is unitarizable
exactly when both factors are unitarizable, and then so is the original
irreducible module.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem isUnitarizable_iff_factors_of_finiteIndex_pullback_embedding
    {K₁ K₂ L₁ L₂ V₁ V₂ : Type*} [Group K₁] [Group K₂]
    [LieRing L₁] [LieAlgebra ℝ L₁] [LieRing L₂] [LieAlgebra ℝ L₂]
    [AddCommGroup V₁] [Module ℂ V₁] [Nontrivial V₁]
    [AddCommGroup V₂] [Module ℂ V₂] [Nontrivial V₂] [Nontrivial V]
    (H : Subgroup K) [H.FiniteIndex]
    (ρ : Representation ℂ K V) (d : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (adj : K → L →ₗ[ℝ] L)
    (hcov : ∀ k X v, ρ k (d X v) =
      d (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℝ] ℂ) (adj k) X) (ρ k v))
    (hirr : ∀ S : Submodule ℂ V, (∀ k v, v ∈ S → ρ k v ∈ S) →
      (∀ X v, v ∈ S → realLieAction d X v ∈ S) → S = ⊥ ∨ S = ⊤)
    (p : K₁ × K₂ →* H) (hp : Function.Surjective p) (r : L₁ × L₂ →ₗ⁅ℝ⁆ L)
    (hr : Function.Surjective r) (ρ₁ : Representation ℂ K₁ V₁) (ρ₂ : Representation ℂ K₂ V₂)
    (d₁ : L₁ →ₗ⁅ℝ⁆ Module.End ℂ V₁) (d₂ : L₂ →ₗ⁅ℝ⁆ Module.End ℂ V₂)
    (j : (Representation.tprod (ρ₁.comp (MonoidHom.fst K₁ K₂))
      (ρ₂.comp (MonoidHom.snd K₁ K₂))).IntertwiningMap ((ρ.comp H.subtype).comp p))
    (hj : Function.Injective j)
    (hjL : ∀ X w, j (tensorProductLieAction d₁ d₂ X w) = realLieAction d (r X) (j w)) :
    IsUnitarizable ρ (realLieAction d) ↔ IsUnitarizable ρ₁ d₁ ∧ IsUnitarizable ρ₂ d₂ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V₁)
  obtain ⟨w, hw⟩ := exists_ne (0 : V₂)
  have ht : v ⊗ₜ[ℂ] w ≠ 0 := by
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℂ hv
    let T := (TensorProduct.lid ℂ V₂).toLinearMap.comp (f.rTensor V₂)
    intro h
    exact hw (by simpa [T, hf] using congrArg T h)
  let : Nontrivial (V₁ ⊗[ℂ] V₂) := ⟨⟨_, 0, ht⟩⟩
  let π := Representation.tprod (ρ₁.comp (MonoidHom.fst K₁ K₂))
    (ρ₂.comp (MonoidHom.snd K₁ K₂))
  have h₁ := isUnitarizable_iff_of_finiteIndex_pullback_embedding
    (P := K₁ × K₂) (M := L₁ × L₂) (W := V₁ ⊗[ℂ] V₂) H ρ d adj hcov hirr
    p hp r hr π (tensorProductLieAction d₁ d₂) j hj hjL
  exact h₁.trans (isUnitarizable_externalTensorProduct_iff ρ₁ ρ₂ d₁ d₂)

set_option backward.isDefEq.respectTransparency false in
/-- When the first factor is the split central line, its contribution to
the finite-index tensor criterion is the purely imaginary parameter condition.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem isUnitarizable_iff_splitCenter_of_finiteIndex_pullback_embedding
    {C K₀ Z L₀ V₀ : Type*} [Group C] [Group K₀]
    [LieRing Z] [LieAlgebra ℝ Z] [LieRing L₀] [LieAlgebra ℝ L₀]
    [AddCommGroup V₀] [Module ℂ V₀] [Nontrivial V₀] [Nontrivial V]
    (H : Subgroup K) [H.FiniteIndex]
    (ρ : Representation ℂ K V) (d : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (adj : K → L →ₗ[ℝ] L)
    (hcov : ∀ k X v, ρ k (d X v) =
      d (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℝ] ℂ) (adj k) X) (ρ k v))
    (hirr : ∀ S : Submodule ℂ V, (∀ k v, v ∈ S → ρ k v ∈ S) →
      (∀ X v, v ∈ S → realLieAction d X v ∈ S) → S = ⊥ ∨ S = ⊤)
    (p : C × K₀ →* H) (hp : Function.Surjective p) (r : Z × L₀ →ₗ⁅ℝ⁆ L)
    (hr : Function.Surjective r) (π : Representation ℂ K₀ V₀)
    (d₀ : L₀ →ₗ⁅ℝ⁆ Module.End ℂ V₀)
    (ν : Z →ₗ[ℝ] ℂ) (dZ : Z →ₗ⁅ℝ⁆ Module.End ℂ ℂ) (hZ : ∀ X z, dZ X z = ν X • z)
    (j : (Representation.tprod ((Representation.trivial ℂ C ℂ).comp (MonoidHom.fst C K₀))
      (π.comp (MonoidHom.snd C K₀))).IntertwiningMap ((ρ.comp H.subtype).comp p))
    (hj : Function.Injective j)
    (hjL : ∀ X w, j (tensorProductLieAction dZ d₀ X w) = realLieAction d (r X) (j w)) :
    IsUnitarizable ρ (realLieAction d) ↔ (∀ X, (ν X).re = 0) ∧ IsUnitarizable π d₀ :=
  (isUnitarizable_iff_factors_of_finiteIndex_pullback_embedding H ρ d adj hcov hirr
    p hp r hr (Representation.trivial ℂ C ℂ) π dZ d₀ j hj hjL).trans
    (and_congr_left' (isUnitarizable_splitCentralLine_iff (K := C) ν dZ hZ))

end Langlands.RealCoveringGroups
