import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.TangentIdeal
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.HarishChandraModules

/-! # Tangent vectors at the identity separate the cotangent space -/

noncomputable section

open Module Langlands.RealCoveringGroups Langlands.LinearAlgebraicGroups

namespace Langlands.HarishChandra.Orbit

/-- Every nonzero class in the cotangent space is detected by a derivation.

Blueprint: harish_chandra.identity_cotangent
-/
theorem cotangent_separation {A : Type*} [CommRing A] [Algebra ℂ A]
    (u : A →ₐ[ℂ] ℂ) (a : A) (ha : a ∈ RingHom.ker u)
    (h : ∀ l : Dual ℂ A, (∀ x y, l (x*y) = u x * l y + u y * l x) → l a = 0) :
    a ∈ RingHom.ker u ^ 2 := by
  let m := RingHom.ker u
  let W := (m ^ 2 : Ideal A).restrictScalars ℂ
  by_contra hn
  obtain ⟨f,hf,hf'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (show a ∉ W from hn) inferInstance
  let t : End ℂ A := LinearMap.id - (Algebra.linearMap ℂ A).comp u.toLinearMap
  have ht (x) : t x = x - algebraMap ℂ A (u x) := rfl
  have hm (x) : t x ∈ m := by
    change u (t x) = 0
    rw [ht,map_sub,u.commutes,Algebra.algebraMap_self_apply,sub_self]
  have he (x y) : t (x*y) = u x • t y + u y • t x + t x * t y := by
    simp only [ht,map_mul,Algebra.smul_def]
    ring
  have hh := h (f.comp t) (by
    intro x y
    have hz : f (t x * t y) = 0 := by
      have hv : t x * t y ∈ W := by
        change t x * t y ∈ m ^ 2
        rw [pow_two]
        exact Ideal.mul_mem_mul (hm x) (hm y)
      have hw : f (t x * t y) ∈ W.map f := ⟨_,hv,rfl⟩
      rwa [hf',Submodule.mem_bot] at hw
    rw [LinearMap.comp_apply,he,map_add,map_add,map_smul,map_smul,hz,add_zero]
    rfl)
  rw [LinearMap.comp_apply,ht,RingHom.mem_ker.mp ha,map_zero,sub_zero] at hh
  exact hf hh

attribute [local instance] counitAlgebra in
/-- On a coordinate Hopf algebra the identity derivations suffice.

Blueprint: harish_chandra.identity_cotangent
-/
theorem identity_cotangent {K : Type*} [Group K] (G : ComplexAffineGroup K)
    (a : G.Coord) (ha : a ∈ RingHom.ker (Bialgebra.counitAlgHom ℂ G.Coord))
    (h : ∀ Y, G.tangent Y a = 0) :
    a ∈ RingHom.ker (Bialgebra.counitAlgHom ℂ G.Coord) ^ 2 := by
  refine cotangent_separation _ a ha (fun l hl ↦ ?_)
  let d : Derivation ℂ G.Coord ℂ := Derivation.mk' l hl
  let Y := identityDerivationEquivLeftInvariant ℂ G.Coord d
  exact (counit_extendIdentityDerivation ℂ G.Coord d a).symm.trans (h Y)

end Langlands.HarishChandra.Orbit
