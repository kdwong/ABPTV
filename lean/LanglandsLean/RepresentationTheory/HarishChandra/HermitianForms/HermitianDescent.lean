import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.HermitianDuality

/-! # Hermitian descent through a simultaneous quotient -/

noncomputable section

open Langlands.RealCoveringGroups Module
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {C K V W g : Type*} [Group C] [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {r : C →* K} {U : Set g} {G : ComplexAffineGroup K}
  {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ End ℂ V}
  {τ : Representation ℂ K W} {d : g →ₗ⁅ℂ⁆ End ℂ W}
  {D : W ≃ₗ⋆[ℂ] (finitePart ρ.dual).toSubmodule}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1700000 in
/-- Descent to any surjective realization of the quotient by the radical.

Blueprint: harish_chandra.hermitian_descent
-/
theorem IsInvariantSesquilinear.descent {B : V →ₗ⋆[ℂ] Dual ℂ V}
    (h : IsInvariantSesquilinear r U ρ σ B) (hs : B.IsSymm)
    (q : Hom ρ σ τ d) (hq : Function.Surjective q)
    (hk : ∀ v, (∀ w, B v w = 0) ↔ q v = 0) :
    ∃! H : W →ₗ⋆[ℂ] Dual ℂ W, IsInvariantSesquilinear r U τ d H ∧ H.IsSymm ∧
      H.Nondegenerate ∧ ∀ v w, H (q v) (q w) = B v w := by
  obtain ⟨s,he⟩ := q.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq)
  have hq₀ (x) : q (s x) = x := DFunLike.congr_fun he x
  let H : W →ₗ⋆[ℂ] Dual ℂ W := s.dualMap.comp (B.comp s)
  have hr (v w) : B (s (q v)) w = B v w := by
    have hw := (hk (s (q v) - v)).mpr (by rw [map_sub,hq₀,sub_self]) w
    rwa [map_sub,LinearMap.sub_apply,sub_eq_zero] at hw
  have hh (v w) : H (q v) (q w) = B v w := by
    change B (s (q v)) (s (q w)) = _
    rw [hr,← hs.eq (s (q w)) v,hr,hs.eq]
  have hi : H.IsSymm := ⟨fun v w ↦ hs.eq (s v) (s w)⟩
  have hn (x) (hx : ∀ y, H x y = 0) : x = 0 := by
    obtain ⟨v,rfl⟩ := hq x
    apply (hk v).mp
    exact fun w ↦ (hh v w).symm.trans (hx _)
  refine ⟨H,⟨⟨?_,?_⟩,hi,⟨hn,fun x hx ↦ hn x (fun y ↦ hi.eq_iff.mpr (hx y))⟩,hh⟩,?_⟩
  · intro k x y
    obtain ⟨v,rfl⟩ := hq x
    obtain ⟨w,rfl⟩ := hq y
    have he₁ (u) : τ (r k) (q u) = q (ρ (r k) u) := (q.group.isIntertwining _ _ _ _).symm
    rw [he₁,he₁,hh,hh,h.compact]
  · intro X hX x y
    obtain ⟨v,rfl⟩ := hq x
    obtain ⟨w,rfl⟩ := hq y
    rw [← q.lie,← q.lie,hh,hh,h.lie X hX]
  intro F hF
  ext x y
  obtain ⟨v,rfl⟩ := hq x
  obtain ⟨w,rfl⟩ := hq y
  exact (hF.2.2.2 _ _).trans (hh v w).symm

end Langlands.HarishChandra
