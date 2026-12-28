import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.KillingOrbit
import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.TranslationDescent
import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.CoordinateTangent

/-! # Regular functions on the compact orbit of a symmetric pair -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Orbit

variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
    [HasCentralRadical ℂ g] (P : HarishChandraPair K g) (a : g)
  (ha : (ad ℂ g a).IsSemisimple) (hk : ∀ Z, killingForm ℂ g a (P.embedding Z) = 0)
  (s : Submodule ℂ g) (hs : ∀ X, ∃ Z Y, Y ∈ s ∧ X = P.embedding Z + Y)
  (hb : ∀ Y ∈ s, ∀ X ∈ s, ∃ Z, ⁅Y,X⁆ = P.embedding Z)

set_option quotPrecheck false
local notation "R" => coadjoint P (killingForm ℂ g a)
local notation "A" => coordinateRing (coadjoint P (killingForm ℂ g a))

include ha hk hs hb

set_option maxHeartbeats 650000 in
/-- Infinitesimal right translations span the tangent spaces at all complex points.

Blueprint: harish_chandra.symmetric_orbit
-/
theorem compact_tangent
    (D : P.group.Lie →ₗ[ℂ] End ℂ A)
    (hD : ∀ Z (b : A) k, ∃ c, (∀ h, P.group.point h c = b.val (k*h)) ∧
      P.group.tangent Z c = (D Z b).val k)
    (hd : ∀ Z x y, D Z (x*y) = D Z x * y + x * D Z y)
    (u : A →ₐ[ℂ] ℂ) (b : A) (hc : b ∈ RingHom.ker u) (hz : ∀ Z, u (D Z b) = 0) :
    b ∈ RingHom.ker u ^ 2 := by
  have hv (Z) : coordinateMap R (P.embedding Z) = 0 := by
    refine Subtype.ext (funext fun k ↦ ?_)
    obtain ⟨Y,_,hy⟩ := P.equivariant k Z
    change killingForm ℂ g a (P.adjoint k (P.embedding Z)) = 0
    rw [← hy,hk]
  refine coordinate_tangent R u D hd ?_ b hc hz
  intro X hx
  obtain ⟨Z,X,hX,rfl⟩ := hs X
  have he : centered R u (P.embedding Z + X) = centered R u X := by
    have hz : coadjoint P (killingForm ℂ g a) (P.embedding Z) = 0 := congrArg Subtype.val (hv Z)
    unfold centered
    rw [map_add,hz,zero_add,map_add,hv,zero_add]
  rw [he]
  apply killing_relation P a ha u
  intro Y
  obtain ⟨W,Y,hY,rfl⟩ := hs Y
  obtain ⟨V,hv'⟩ := hb Y hY X hX
  have ht := hx W
  rw [map_add,hv,zero_add,differentiate_coordinates P _ D hD] at ht
  rw [add_lie,hv',map_add,hv,add_zero]
  exact ht

set_option maxHeartbeats 650000 in
/-- The stabilizer condition on the full group suffices. The orbit
is not required to be connected.

Blueprint: harish_chandra.symmetric_orbit
-/
theorem symmetric_orbit {H : Type*} [Group H] (i : H →* K)
    (hi : ∀ k, (∀ X, killingForm ℂ g a (P.adjoint k X) = killingForm ℂ g a X) →
      ∃ h, k = i h) (f : K → ℂ) (hf : P.group.Regular f)
    (hf' : ∀ h k, f (i h * k) = f k) :
    f ∈ Algebra.adjoin ℂ (Set.range (Parabolic.orbitCoordinate P (killingForm ℂ g a))) := by
  have := P.finite
  have : Module.Finite ℂ P.group.Lie :=
    Module.Finite.of_injective P.embedding.toLinearMap P.injective
  have := finite_coordinates R
  rw [uncentered]
  refine translation_descent (regular_coordinates P _) (right_coordinates P _)
    (compact_tangent P a ha hk s hs hb) hf ?_
  intro x y h
  have he (X) := h _ (coordinateMap R (P.adjoint y⁻¹ X)).property
  have hu : ∀ X, killingForm ℂ g a (P.adjoint (x*y⁻¹) X) = killingForm ℂ g a X := by
    intro X
    have h₀ : killingForm ℂ g a (P.adjoint x (P.adjoint y⁻¹ X)) =
        killingForm ℂ g a (P.adjoint y (P.adjoint y⁻¹ X)) := he X
    rw [map_mul,End.mul_apply,h₀,← End.mul_apply,← map_mul,mul_inv_cancel,map_one,End.one_apply]
  obtain ⟨z,hz⟩ := hi _ hu
  rw [mul_inv_eq_iff_eq_mul.mp hz,hf']

end Langlands.HarishChandra.Orbit
