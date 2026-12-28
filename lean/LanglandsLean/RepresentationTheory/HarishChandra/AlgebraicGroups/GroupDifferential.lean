import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.TangentFunctions
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Differentiation of a morphism of complex affine groups -/

noncomputable section

open Langlands.RealCoveringGroups Module

namespace Langlands.HarishChandra.Orbit

variable {H K : Type*} [Group H] [Group K] {Q : ComplexAffineGroup H}
  {G : ComplexAffineGroup K} {j : H →* K} {q : G.Coord →ₐ[ℂ] Q.Coord}
  (hp : ∀ x f, Q.point x (q f) = G.point (j x) f)

include hp

/-- Apply the two invariant derivations at arbitrary points. -/
theorem differentiated_pullback {Y : Q.Lie} {Z : G.Lie}
    (h : ∀ f, Q.tangent Y (q f) = G.tangent Z f) (f : G.Coord) :
    q (Z.val f) = Y.val (q f) := by
  refine Q.separates fun x ↦ ?_
  obtain ⟨a,ha,ha'⟩ := invariant_value Q Y (q f) x
  obtain ⟨b,hb,hb'⟩ := invariant_value G Z f (j x)
  have he : a = q b := Q.separates fun k ↦ by rw [ha,hp,hp,hb,map_mul]
  rw [hp,← hb',← ha',he,h]

/-- The Lie homomorphism characterized by differentiation of pullbacks.

Blueprint: harish_chandra.group_differential
-/
theorem groupDifferential :
    ∃! t : Q.Lie →ₗ⁅ℂ⁆ G.Lie, ∀ Y f, Q.tangent Y (q f) = G.tangent (t Y) f := by
  have h (Y : Q.Lie) : ∃ X : G.Lie, ∀ f, Q.tangent Y (q f) = G.tangent X f := by
    obtain ⟨X,hX⟩ := exists_tangent G ((Q.tangent Y).comp q.toLinearMap) (by
      intro f g
      change Q.tangent Y (q (f*g)) =
        G.point 1 f * Q.tangent Y (q g) + G.point 1 g * Q.tangent Y (q f)
      rw [map_mul,tangent_product,hp,hp,map_one j])
    exact ⟨X,fun f ↦ (hX f).symm⟩
  choose t ht using h
  let a : Q.Lie →ₗ⁅ℂ⁆ G.Lie :=
    { toFun := t
      map_add' := fun X Y ↦ tangent_ext fun f ↦ by
        rw [← ht,tangent_add,tangent_add,ht,ht]
      map_smul' := fun c X ↦ tangent_ext fun f ↦ by
        rw [RingHom.id_apply,← ht,tangent_smul,tangent_smul,ht]
      map_lie' := fun {X Y} ↦ tangent_ext fun f ↦ by
        rw [← ht,tangent_lie,tangent_lie,← differentiated_pullback hp (ht Y),
          ← differentiated_pullback hp (ht X),ht,ht] }
  refine ⟨a,ht,fun b hb ↦ ?_⟩
  exact DFunLike.ext b a fun Y ↦ tangent_ext fun f ↦ (hb Y f).symm.trans (ht Y f)

/-- A tangent vector belongs to the Lie algebra of a closed subgroup
if and only if it annihilates the vanishing ideal at the identity.

Blueprint: harish_chandra.group_differential
-/
theorem differential_range (hq : Function.Surjective q)
    {t : Q.Lie →ₗ⁅ℂ⁆ G.Lie} (ht : ∀ Y f, Q.tangent Y (q f) = G.tangent (t Y) f)
    (X : G.Lie) :
    (∃ Y, t Y = X) ↔ ∀ f, q f = 0 → G.tangent X f = 0 := by
  constructor
  · rintro ⟨Y,rfl⟩ f hf
    rw [← ht,hf,map_zero]
  intro h
  obtain ⟨s,hs⟩ := q.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hq)
  let d := (G.tangent X).comp s
  have hd (f) : d (q f) = G.tangent X f := by
    apply sub_eq_zero.mp
    change G.tangent X (s (q f)) - G.tangent X f = 0
    rw [← map_sub]
    refine h _ ?_
    rw [map_sub,sub_eq_zero]
    exact LinearMap.congr_fun hs (q f)
  obtain ⟨Y,hY⟩ := exists_tangent Q d (by
    intro f g
    obtain ⟨a,rfl⟩ := hq f
    obtain ⟨b,rfl⟩ := hq g
    rw [← map_mul,hd,tangent_product,hp,hp,map_one j,hd,hd])
  exact ⟨Y,tangent_ext fun f ↦ (ht Y f).symm.trans ((hY _).trans (hd f))⟩

end Langlands.HarishChandra.Orbit
