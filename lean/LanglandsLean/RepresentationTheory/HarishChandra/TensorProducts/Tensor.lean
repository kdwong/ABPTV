import LanglandsLean.RepresentationTheory.HarishChandra.Modules.Relations
import LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.RationalRestriction
import Mathlib.Algebra.Lie.TensorProduct

/-! # Diagonal tensor products of algebraic pair modules -/

noncomputable section

open Langlands.RealCoveringGroups

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V}
  {τ : Representation ℂ K W} {δ : g →ₗ⁅ℂ⁆ Module.End ℂ W}
  {P : HarishChandraPair K g}

open scoped TensorProduct

/-- The diagonal Lie action on a tensor product. -/
def diagonal (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V) (δ : g →ₗ⁅ℂ⁆ Module.End ℂ W) :
    g →ₗ⁅ℂ⁆ Module.End ℂ (V ⊗[ℂ] W) :=
  letI := LieRingModule.compLieHom V σ
  letI := LieModule.compLieHom V σ
  letI := LieRingModule.compLieHom W δ
  letI := LieModule.compLieHom W δ
  LieModule.toEnd ℂ g (V ⊗[ℂ] W)

theorem diagonal_tmul (X : g) (v : V) (w : W) :
    diagonal σ δ X (v ⊗ₜ[ℂ] w) = σ X v ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] δ X w := by
  change (σ X).rTensor W (v ⊗ₜ[ℂ] w) + (δ X).lTensor V (v ⊗ₜ[ℂ] w) = _
  rw [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]

/-- The diagonal tensor product is an algebraic pair module.

Blueprint: harish_chandra.tensor_dual
-/
theorem tensor (h : IsGKModule P ρ σ) (h' : IsGKModule P τ δ) :
    IsGKModule P (ρ.tprod τ) (diagonal σ δ) := by
  apply isGKModule_of_relations
  let S := relationSpace P (joint (ρ.tprod τ) (diagonal σ δ))
  intro t
  change t ∈ S
  induction t using TensorProduct.induction_on with
  | zero => exact S.zero_mem
  | add _ _ hx hy => exact S.add_mem hx hy
  | tmul v w =>
    apply relations_at
    · intro k X
      simp only [Representation.tprod_apply, diagonal_tmul, map_add, TensorProduct.map_tmul,
        h.2.1, h'.2.1]
    · obtain ⟨U, hv, hU⟩ := h.1.1 v
      obtain ⟨T, hw, hT⟩ := h'.1.1 w
      let i := TensorProduct.map U.toSubmodule.subtype T.toSubmodule.subtype
      refine ⟨i.range, Module.Finite.range i, fun k ↦ ?_⟩
      exact ⟨(⟨ρ k v, U.apply_mem_toSubmodule k hv⟩ : U.toSubmodule) ⊗ₜ[ℂ]
        (⟨τ k w, T.apply_mem_toSubmodule k hw⟩ : T.toSubmodule), by
          simp only [i, TensorProduct.map_tmul, Submodule.subtype_apply, Representation.tprod_apply]⟩
    · intro Y l
      rw [diagonal_tmul, map_add]
      exact ComplexAffineGroup.bilinear_differential h.1 (h.2.2 Y) (h'.2.2 Y) (TensorProduct.curry l) v w

end Langlands.HarishChandra

