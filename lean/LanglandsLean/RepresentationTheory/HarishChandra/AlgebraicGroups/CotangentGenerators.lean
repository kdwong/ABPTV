import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.LinearCoordinates
import Mathlib.Tactic.Ring

/-! # Linear generation of the cotangent space -/

noncomputable section

namespace Langlands.HarishChandra.Orbit

variable {K V : Type*} [AddCommGroup V] [Module ℂ V]
  (R : V →ₗ[ℂ] K → ℂ) (u : coordinateRing R →ₐ[ℂ] ℂ)

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
/-- A linear combination of coordinates is again a single coordinate.
After centering, every class in the cotangent space has this form.

Blueprint: harish_chandra.linear_coordinates
-/
theorem cotangent_generators (a : coordinateRing R) (ha : a ∈ RingHom.ker u) :
    ∃ X, a - (coordinateMap R X - algebraMap ℂ (coordinateRing R) (u (coordinateMap R X)))
      ∈ RingHom.ker u ^ 2 := by
  let A := coordinateRing R
  let m := RingHom.ker u
  let D : Module.End ℂ A := LinearMap.id - (Algebra.linearMap ℂ A).comp u.toLinearMap
  let F := D.comp (coordinateMap R)
  have hv (x : A) : D x = x - algebraMap ℂ A (u x) := rfl
  have hm (x : A) : D x ∈ m := by
    change u (D x) = 0
    rw [hv,map_sub,u.commutes,Algebra.algebraMap_self_apply,sub_self]
  have ht (x : A) (hx : x ∈ Algebra.adjoin ℂ ((fun f : A ↦ f.val) ⁻¹' Set.range R)) :
      ∃ X, D x - F X ∈ m ^ 2 := by
    induction hx using Algebra.adjoin_induction with
    | mem x h =>
      obtain ⟨X,hX⟩ := h
      have he : coordinateMap R X = x := Subtype.ext hX
      exact ⟨X,by rw [show F X = D (coordinateMap R X) from rfl,he,sub_self]; exact Ideal.zero_mem _⟩
    | algebraMap c =>
      refine ⟨0,?_⟩
      rw [map_zero,sub_zero,hv,u.commutes,Algebra.algebraMap_self_apply,sub_self]
      exact Ideal.zero_mem _
    | add x y _ _ hx hy =>
      obtain ⟨X,hX⟩ := hx
      obtain ⟨Y,hY⟩ := hy
      refine ⟨X+Y,?_⟩
      rw [map_add,map_add,add_sub_add_comm]
      exact Ideal.add_mem _ hX hY
    | mul x y _ _ hx hy =>
      obtain ⟨X,hX⟩ := hx
      obtain ⟨Y,hY⟩ := hy
      refine ⟨u y • X + u x • Y,?_⟩
      have h : D (x*y) - F (u y • X + u x • Y) =
          D x * D y + (algebraMap ℂ A (u y) * (D x - F X) +
            algebraMap ℂ A (u x) * (D y - F Y)) := by
        rw [map_add,map_smul,map_smul,Algebra.smul_def,Algebra.smul_def,hv,hv,hv,map_mul,map_mul]
        ring
      rw [h]
      refine Ideal.add_mem _ ?_ (Ideal.add_mem _
        (Ideal.mul_mem_left _ _ hX) (Ideal.mul_mem_left _ _ hY))
      rw [pow_two]
      exact Ideal.mul_mem_mul (hm x) (hm y)
  obtain ⟨X,hX⟩ := ht a (by
    rw [Algebra.adjoin_adjoin_coe_preimage]
    exact Algebra.mem_top)
  rw [hv,RingHom.mem_ker.mp ha,map_zero,sub_zero] at hX
  exact ⟨X,hX⟩

end Langlands.HarishChandra.Orbit
