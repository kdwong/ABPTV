import LanglandsLean.RepresentationTheory.RealCoveringGroups.JointSubquotientDescent
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviTensorUnitarity

/-! # The split central criterion from the product principal series -/

noncomputable section

open scoped TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K C K₀ L Z L₀ V V' U U' V₀ : Type*} [Group K] [Group C] [Group K₀]
  [LieRing L] [LieAlgebra ℝ L] [LieRing Z] [LieAlgebra ℝ Z] [LieRing L₀] [LieAlgebra ℝ L₀]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  [AddCommGroup U] [Module ℂ U] [AddCommGroup U'] [Module ℂ U']
  [AddCommGroup V₀] [Module ℂ V₀] [Nontrivial V₀]

local instance leviDistinguishedProductModuleReal (T : Type*) [AddCommGroup T] [Module ℂ T] :
    Module ℝ T :=
  Module.restrictScalars ℝ ℂ T

local instance leviDistinguishedProductScalarTower (T : Type*) [AddCommGroup T] [Module ℂ T] :
    IsScalarTower ℝ ℂ T :=
  IsScalarTower.restrictScalars ℝ ℂ T

variable (ρ : Representation ℂ K V) (d : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ V)

local notation "𝒜" => jointActionAlgebra ρ d
local notation "κ" => jointActionCompactHom ρ d

local instance leviDistinguishedProductSubmoduleAddCommGroup (S : Submodule 𝒜 V) :
    AddCommGroup S := Submodule.addCommGroup (R := 𝒜) S

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1100000 in
/-- A nonzero joint embedding into a finite-index restriction decides
unitarizability of the original distinguished constituent after
surjective pullback of the compact group and real Lie algebra.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem isUnitarizableDistinguishedConstituent_iff_of_finiteIndex_embedding
    {K' M W : Type*} [Group K'] [LieRing M] [LieAlgebra ℝ M]
    [AddCommGroup W] [Module ℂ W] [Nontrivial W]
    (H : Subgroup K) [H.FiniteIndex] (p : K' →* H) (hp : Function.Surjective p)
    (r : M →ₗ⁅ℝ⁆ L) (hr : Function.Surjective r)
    (adj : K → L →ₗ[ℝ] L)
    (hcov : ∀ k X v, ρ k (d X v) =
      d (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℝ] ℂ) (adj k) X) (ρ k v))
    (μ : Representation ℂ K U) (hD : HasDistinguishedJointTypeSubquotient μ ρ d)
    (S : Submodule 𝒜 V) (N : Submodule 𝒜 S) (hs : IsSimpleModule 𝒜 (S ⧸ N))
    (f : μ.IntertwiningMap (algebraActionRepresentation κ (S ⧸ N))) (hf : f ≠ 0)
    (π : Representation ℂ K' W) (a : M →ₗ⁅ℝ⁆ Module.End ℂ W)
    (j : π.IntertwiningMap ((algebraActionRepresentation κ (S ⧸ N)).comp (H.subtype.comp p)))
    (hj : Function.Injective j)
    (hLie : ∀ X w, j (a X w) =
      realLieAction (jointActionModuleLieHom ρ d (S ⧸ N)) (r X) (j w)) :
    IsUnitarizableDistinguishedConstituent ρ d μ ↔ IsUnitarizable π a := by
  let Q := S ⧸ N
  let ρQ := algebraActionRepresentation κ Q
  let dQ := jointActionModuleLieHom ρ d Q
  let : Nontrivial Q := IsSimpleModule.nontrivial 𝒜 Q
  have hcovQ := jointActionModuleLieHom_covariant (W := Q) ρ d
    (fun k ↦ TensorProduct.map (LinearMap.id : ℂ →ₗ[ℝ] ℂ) (adj k)) hcov
  have hirr (A : Submodule ℂ Q) (hK : ∀ k v, v ∈ A → ρQ k v ∈ A)
      (hL : ∀ X v, v ∈ A → realLieAction dQ X v ∈ A) : A = ⊥ ∨ A = ⊤ := by
    apply (isSimpleModule_jointActionModule_iff ρ d).mp hs A hK
    intro X v hv
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul z X =>
      rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, LinearMap.smul_apply]
      exact A.smul_mem z (hL X v hv)
    | add X Y hX hY =>
      rw [map_add, LinearMap.add_apply]
      exact A.add_mem hX hY
  exact (isUnitarizableDistinguishedConstituent_iff ρ d μ hD S N hs f hf).trans
    (isUnitarizable_iff_of_finiteIndex_pullback_embedding
      H ρQ dQ adj hcovQ hirr p hp r hr π a j hj hLie)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- The criterion on the original distinguished constituent induced by a
surjective comparison with the split central line tensored with the
derived constituent. The product compact type is assumed to descend
and to specify a unique simple subquotient after restriction.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem isUnitarizableDistinguishedConstituent_iff_splitCenter_of_productComparison
    (H : Subgroup K) [H.FiniteIndex] (p : C × K₀ →* H) (hp : Function.Surjective p)
    (r : Z × L₀ →ₗ⁅ℝ⁆ L) (hr : Function.Surjective r)
    (t : (ℂ ⊗[ℝ] (Z × L₀)) →ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] L)) (ht : Function.Surjective t)
    (ht' : ∀ X, t (1 ⊗ₜ[ℝ] X) = 1 ⊗ₜ[ℝ] r X)
    (ρ' : Representation ℂ (C × K₀) V')
    (d' : (ℂ ⊗[ℝ] (Z × L₀)) →ₗ⁅ℂ⁆ Module.End ℂ V')
    (e : Representation.Equiv ρ' ((ρ.comp H.subtype).comp p))
    (he : ∀ X v, e (d' X v) = d (t X) (e v))
    (adj : K → L →ₗ[ℝ] L)
    (hcov : ∀ k X v, ρ k (d X v) =
      d (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℝ] ℂ) (adj k) X) (ρ k v))
    (μ₀ : Representation ℂ K U') (hD₀ : HasDistinguishedJointTypeSubquotient μ₀ ρ d)
    (S : Submodule 𝒜 V) (N : Submodule 𝒜 S) (hs : IsSimpleModule 𝒜 (S ⧸ N))
    (f₀ : μ₀.IntertwiningMap (algebraActionRepresentation κ (S ⧸ N))) (hf₀ : f₀ ≠ 0)
    (μ : Representation ℂ H U)
    (f : μ.IntertwiningMap ((algebraActionRepresentation κ (S ⧸ N)).comp H.subtype))
    (hf : f ≠ 0) (hD : HasDistinguishedJointTypeSubquotient μ (ρ.comp H.subtype) d)
    (π : Representation ℂ K₀ V₀) (d₀ : L₀ →ₗ⁅ℝ⁆ Module.End ℂ V₀)
    (ν : Z →ₗ[ℝ] ℂ) (dZ : Z →ₗ⁅ℝ⁆ Module.End ℂ ℂ) (hZ : ∀ X z, dZ X z = ν X • z)
    (s : (ℂ ⊗[ℝ] (Z × L₀)) →ₗ⁅ℂ⁆ Module.End ℂ (ℂ ⊗[ℂ] V₀))
    (hs' : ∀ X w, s (1 ⊗ₜ[ℝ] X) w = tensorProductLieAction dZ d₀ X w)
    (hW : IsSimpleJointTypeSubquotient ρ' d' (μ.comp p)
      (Representation.tprod ((Representation.trivial ℂ C ℂ).comp (MonoidHom.fst C K₀))
        (π.comp (MonoidHom.snd C K₀))) s) :
    IsUnitarizableDistinguishedConstituent ρ d μ₀ ↔
      (∀ X, (ν X).re = 0) ∧ IsUnitarizable π d₀ := by
  obtain ⟨j, hj, hjL⟩ := exists_jointEmbedding_of_surjective_pullback_finiteIndex ρ' d' d
    H p hp t ht e he (fun k ↦ TensorProduct.map (LinearMap.id : ℂ →ₗ[ℝ] ℂ) (adj k))
    hcov S N hs μ f hf hD _ s hW
  have hjR (X : Z × L₀) (w : ℂ ⊗[ℂ] V₀) :
      j (tensorProductLieAction dZ d₀ X w) =
        realLieAction (jointActionModuleLieHom ρ d (S ⧸ N)) (r X) (j w) := by
    rw [← hs' X w]
    exact (hjL (1 ⊗ₜ[ℝ] X) w).trans
      (congrArg (fun y ↦ jointActionModuleLieHom ρ d (S ⧸ N) y (j w)) (ht' X))
  let : Nontrivial (ℂ ⊗[ℂ] V₀) := (TensorProduct.lid ℂ V₀).surjective.nontrivial
  let π' := Representation.tprod ((Representation.trivial ℂ C ℂ).comp (MonoidHom.fst C K₀))
    (π.comp (MonoidHom.snd C K₀))
  exact (isUnitarizableDistinguishedConstituent_iff_of_finiteIndex_embedding ρ d
    H p hp r hr adj hcov μ₀ hD₀ S N hs f₀ hf₀ π' (tensorProductLieAction dZ d₀) j hj hjR).trans
    ((isUnitarizable_externalTensorProduct_iff (Representation.trivial ℂ C ℂ) π dZ d₀).trans
      (and_congr_left' (isUnitarizable_splitCentralLine_iff (K := C) ν dZ hZ)))

end Langlands.RealCoveringGroups
