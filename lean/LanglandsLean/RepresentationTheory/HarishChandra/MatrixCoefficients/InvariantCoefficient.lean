import LanglandsLean.RepresentationTheory.HarishChandra.Modules.HarishChandraModules

/-! # Left-invariant derivations on regular matrix coefficients -/

noncomputable section

open Module Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups
open scoped TensorProduct

namespace Langlands.HarishChandra.Orbit

variable {K : Type*} [Group K] (G : ComplexAffineGroup K)

attribute [local instance] counitAlgebra in
/-- The value of a left-invariant derivation at any point is the
tangent at the identity of the corresponding left translate.

Blueprint: harish_chandra.invariant_coefficient
-/
theorem invariant_value (Y : G.Lie) (a : G.Coord) (k : K) :
    ∃ b, (∀ h, G.point h b = G.point (k*h) a) ∧ G.tangent Y b = G.point k (Y.val a) := by
  let t := Coalgebra.comul (R := ℂ) a
  refine ⟨TensorProduct.lid ℂ G.Coord ((G.point k).toLinearMap.rTensor G.Coord t),
    fun h ↦ (ComplexAffineGroup.contraction_coefficient G t (G.point k).toLinearMap
      (G.point h).toLinearMap).trans (G.point_mul k h a).symm,?_⟩
  have he : TensorProduct.rid ℂ G.Coord ((G.tangent Y).lTensor G.Coord t) = Y.val a := by
    change extendIdentityDerivation ℂ G.Coord
      (evaluateDerivationAtIdentity ℂ G.Coord Y.val) a = Y.val a
    rw [extend_evaluateDerivationAtIdentity _ _ Y.val Y.property]
  rw [ComplexAffineGroup.contraction_coefficient,he]
  rfl

variable {G} {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V} {Y : G.Lie} {T : End ℂ V}

/-- A single infinitesimal equation on the vector implies the same
equation for every coefficient on the whole group.

Blueprint: harish_chandra.invariant_coefficient
-/
theorem invariant_coefficient (h : G.HasDifferential ρ Y T)
    (v : V) (hv : T v = 0) (f : Dual ℂ V) (a : G.Coord)
    (ha : ∀ k, G.point k a = f (ρ k v)) : Y.val a = 0 := by
  refine G.separates fun k ↦ ?_
  obtain ⟨b,hb,hb'⟩ := invariant_value G Y a k
  obtain ⟨c,hc,hc'⟩ := h v (f.comp (ρ k))
  have he : b = c := G.separates fun z ↦ by rw [hb,hc,ha,map_mul,End.mul_apply]; rfl
  rw [← hb',he,hc',hv,map_zero,map_zero]

end Langlands.HarishChandra.Orbit
