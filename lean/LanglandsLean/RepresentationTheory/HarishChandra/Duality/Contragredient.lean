import LanglandsLean.RepresentationTheory.HarishChandra.Duality.FinitePart
import LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.Tensor

/-! # The contragredient of an algebraic pair module -/

noncomputable section

open Langlands.RealCoveringGroups

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ K V}
  {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V} {P : HarishChandraPair K g}

open scoped TensorProduct

/-- Negative transpose on the full algebraic dual. -/
def negativeTranspose (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V) :
    g →ₗ⁅ℂ⁆ Module.End ℂ (Module.Dual ℂ V) :=
  ⟨-(Module.Dual.transpose.comp σ.toLinearMap), fun {X Y} ↦ by
    refine LinearMap.ext fun f ↦ LinearMap.ext fun v ↦ ?_
    change -f (σ ⁅X,Y⁆ v) = -(-f (σ Y (σ X v))) - -(-f (σ X (σ Y v)))
    rw [σ.map_lie, LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
      Module.End.mul_apply, Module.End.mul_apply, map_sub, neg_sub, neg_neg, neg_neg]⟩

theorem dual_covariance (h : IsGKModule P ρ σ) (k : K) (X : g) (f : Module.Dual ℂ V) :
    ρ.dual k (negativeTranspose σ X f) = negativeTranspose σ (P.adjoint k X) (ρ.dual k f) := by
  apply LinearMap.ext
  intro v
  change -f (σ X (ρ k⁻¹ v)) = -f (ρ k⁻¹ (σ (P.adjoint k X) v))
  rw [h.2.1, ← Module.End.mul_apply (P.adjoint k⁻¹) (P.adjoint k), ← map_mul,
    inv_mul_cancel, map_one, Module.End.one_apply]

/-- The action of the Lie algebra carries a finite type into the image of
its tensor product with the adjoint representation. -/
theorem dual_stable (h : IsGKModule P ρ σ) (X : g) :
    (finitePart ρ.dual).toSubmodule ≤
      (finitePart ρ.dual).toSubmodule.comap (negativeTranspose σ X) := by
  rintro f ⟨T, hf, hT⟩
  have := P.finite
  let j : (P.adjoint.tprod T.toRepresentation).IntertwiningMap ρ.dual :=
    ⟨TensorProduct.lift ((negativeTranspose σ).toLinearMap.compl₂ T.toSubmodule.subtype),
      fun k ↦ TensorProduct.ext' fun Y w ↦ (dual_covariance h k Y w.val).symm⟩
  exact ⟨j.range _ _, ⟨X ⊗ₜ[ℂ] (⟨f, hf⟩ : T.toSubmodule), rfl⟩, Module.Finite.range j.toLinearMap⟩

/-- The restricted negative transpose on the finite part. -/
def dualLie (h : IsGKModule P ρ σ) :
    g →ₗ⁅ℂ⁆ Module.End ℂ (finitePart ρ.dual).toSubmodule where
  toFun X := (negativeTranspose σ X).restrict (fun _ hx ↦ dual_stable h X hx)
  map_add' X Y := LinearMap.ext fun f ↦ Subtype.ext (LinearMap.congr_fun
    (map_add (negativeTranspose σ) X Y) f.val)
  map_smul' c X := LinearMap.ext fun f ↦ Subtype.ext (LinearMap.congr_fun
    (map_smul (negativeTranspose σ) c X) f.val)
  map_lie' {X Y} := LinearMap.ext fun f ↦ Subtype.ext (LinearMap.congr_fun
    ((negativeTranspose σ).map_lie X Y) f.val)

/-- Invariance of evaluation determines the differential of the rational
dual action, hence the finite contragredient is again an algebraic pair module.

Blueprint: harish_chandra.tensor_dual
-/
theorem contragredient (h : IsGKModule P ρ σ) : IsGKModule P (dual ρ) (dualLie h) := by
  have hr := rational_dual h.1
  refine ⟨hr, fun k X f ↦ Subtype.ext (dual_covariance h k X f.val), fun Y ↦ ?_⟩
  obtain ⟨D, hd, _⟩ := hr.existsUnique_differential Y
  have e : D = dualLie h (P.embedding Y) := by
    refine LinearMap.ext fun f ↦ Subtype.ext (LinearMap.ext fun v ↦ ?_)
    obtain ⟨a, ha, he⟩ := ComplexAffineGroup.bilinear_differential hr hd (h.2.2 Y)
      (finitePart ρ.dual).toSubmodule.subtype f v
    have ea : a = algebraMap ℂ P.group.Coord (f.val v) := by
      apply P.group.separates
      intro k
      rw [ha, AlgHom.commutes]
      change f.val (ρ k⁻¹ (ρ k v)) = f.val v
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    refine eq_neg_of_add_eq_zero_left (he.symm.trans ?_)
    rw [ea]
    change Coalgebra.counit (R := ℂ) (Y.val (algebraMap ℂ P.group.Coord _)) = 0
    rw [Y.val.map_algebraMap, map_zero]
  rwa [← e]

end Langlands.HarishChandra

