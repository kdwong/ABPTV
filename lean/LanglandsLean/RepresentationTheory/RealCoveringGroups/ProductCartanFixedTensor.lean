import Mathlib.RepresentationTheory.Invariants
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Data.Complex.Basic

/-! # Fixed spaces of external tensor products -/

noncomputable section

open Representation TensorProduct
open scoped BigOperators MonoidAlgebra TensorProduct

namespace Langlands.RealCoveringGroups

variable {G H U V : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
  [Invertible (Fintype.card G : ℂ)] [Invertible (Fintype.card H : ℂ)]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ G U) (σ : Representation ℂ H V)

local notation "R" =>
  Representation.tprod (ρ.comp (MonoidHom.fst G H)) (σ.comp (MonoidHom.snd G H))

private theorem averageMap_eq_sum (r : Representation ℂ G U) :
    r.averageMap = ⅟ (Fintype.card G : ℂ) • ∑ g, r g := by
  simp [Representation.averageMap, GroupAlgebra.average, map_sum]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- The tensor product of the separate fixed spaces is the fixed
space for the product action. The equivalence is induced by the
tensor of the two inclusions.

Blueprint: unitary_shimura.spherical_multiplicity_dual_invariants
-/
def externalTensorFixedEquiv :
    ρ.invariants ⊗[ℂ] σ.invariants ≃ₗ[ℂ] Representation.invariants R := by
  let p : U →ₗ[ℂ] ρ.invariants :=
    ρ.averageMap.codRestrict _ ρ.averageMap_invariant
  let q : V →ₗ[ℂ] σ.invariants :=
    σ.averageMap.codRestrict _ σ.averageMap_invariant
  let J := TensorProduct.map ρ.invariants.subtype σ.invariants.subtype
  have hinv (z : ρ.invariants ⊗[ℂ] σ.invariants) : J z ∈ Representation.invariants R := by
    intro g
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul u v =>
      change TensorProduct.map (ρ g.1) (σ g.2) (J (u ⊗ₜ[ℂ] v)) = J (u ⊗ₜ[ℂ] v)
      rw [show J (u ⊗ₜ[ℂ] v) = u.val ⊗ₜ[ℂ] v.val from TensorProduct.map_tmul _ _ _ _,
        TensorProduct.map_tmul, u.property g.1, v.property g.2]
    | add x y hx hy => simp only [map_add, hx, hy]
  let e : ρ.invariants ⊗[ℂ] σ.invariants →ₗ[ℂ] Representation.invariants R :=
    J.codRestrict _ hinv
  let d := (TensorProduct.map p q).comp (Representation.invariants R).subtype
  have hp : p.comp ρ.invariants.subtype = LinearMap.id := by
    apply LinearMap.ext
    intro u
    exact Subtype.ext (ρ.averageMap_id u.val u.property)
  have hq : q.comp σ.invariants.subtype = LinearMap.id := by
    apply LinearMap.ext
    intro v
    exact Subtype.ext (σ.averageMap_id v.val v.property)
  have hleft : TensorProduct.map ρ.averageMap (LinearMap.id : V →ₗ[ℂ] V) =
      ⅟ (Fintype.card G : ℂ) • ∑ g : G, R (g, 1) := by
    apply TensorProduct.ext
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro v
    change (TensorProduct.map ρ.averageMap LinearMap.id) (u ⊗ₜ[ℂ] v) =
      (⅟ (Fintype.card G : ℂ) • ∑ g : G, R (g, 1)) (u ⊗ₜ[ℂ] v)
    rw [averageMap_eq_sum]
    simp [tprod_apply, TensorProduct.sum_tmul, ← TensorProduct.smul_tmul']
  have hright : TensorProduct.map (LinearMap.id : U →ₗ[ℂ] U) σ.averageMap =
      ⅟ (Fintype.card H : ℂ) • ∑ h : H, R (1, h) := by
    apply TensorProduct.ext
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro v
    change (TensorProduct.map LinearMap.id σ.averageMap) (u ⊗ₜ[ℂ] v) =
      (⅟ (Fintype.card H : ℂ) • ∑ h : H, R (1, h)) (u ⊗ₜ[ℂ] v)
    rw [averageMap_eq_sum]
    simp [tprod_apply, TensorProduct.tmul_sum]
  have hf (x : Representation.invariants R) :
      TensorProduct.map ρ.averageMap (LinearMap.id : V →ₗ[ℂ] V) x.val = x.val := by
    rw [hleft]
    have hx (g : G) : R (g, 1) x.val = x.val := x.property (g, 1)
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, hx, Finset.sum_const,
      Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, invOf_mul_self, one_smul]
  have hg (x : Representation.invariants R) :
      TensorProduct.map (LinearMap.id : U →ₗ[ℂ] U) σ.averageMap x.val = x.val := by
    rw [hright]
    have hx (h : H) : R (1, h) x.val = x.val := x.property (1, h)
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, hx, Finset.sum_const,
      Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, invOf_mul_self, one_smul]
  refine { e with invFun := d, left_inv := ?_, right_inv := ?_ }
  · intro z
    change (TensorProduct.map p q) (J z) = z
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, hp, hq, TensorProduct.map_id]
    rfl
  · intro x
    apply Subtype.ext
    change J ((TensorProduct.map p q) x.val) = x.val
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
    change TensorProduct.map ρ.averageMap σ.averageMap x.val = x.val
    have he : TensorProduct.map ρ.averageMap σ.averageMap =
        (TensorProduct.map ρ.averageMap (LinearMap.id : V →ₗ[ℂ] V)).comp
          (TensorProduct.map (LinearMap.id : U →ₗ[ℂ] U) σ.averageMap) := by
      rw [← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp]
    rw [he, LinearMap.comp_apply, hg x, hf x]

/-- The product fixed-space comparison acts on a pure tensor by
the tensor of the two inclusions.

Blueprint: unitary_shimura.spherical_multiplicity_dual_invariants
-/
theorem externalTensorFixedEquiv_tmul (u : ρ.invariants) (v : σ.invariants) :
    (externalTensorFixedEquiv ρ σ (u ⊗ₜ[ℂ] v)).val = u.val ⊗ₜ[ℂ] v.val := by
  change TensorProduct.map ρ.invariants.subtype σ.invariants.subtype (u ⊗ₜ[ℂ] v) = _
  exact TensorProduct.map_tmul _ _ _ _

end Langlands.RealCoveringGroups
