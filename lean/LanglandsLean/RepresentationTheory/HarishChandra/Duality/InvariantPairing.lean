import LanglandsLean.RepresentationTheory.HarishChandra.Duality.SimpleSocle

/-! # Recovery of the contragredient and its parabolic evaluation -/

noncomputable section

open Langlands.RealCoveringGroups
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V W : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V}
  {τ : Representation ℂ K W} {d : g →ₗ⁅ℂ⁆ Module.End ℂ W}
  {P : HarishChandraPair K g} (h : IsGKModule P ρ σ) (ha : P.group.FiniteMultiplicities ρ)
  (hw : IsGKModule P τ d) (B : W →ₗ[ℂ] Module.Dual ℂ V)
  (hk : ∀ k w v, B (τ k w) v = B w (ρ k⁻¹ v))
  (hg : ∀ X w v, B (d X w) v = - B w (σ X v))
  (hx : ∀ v, (∀ w, B w v = 0) → v = 0)
  (hy : ∀ w, (∀ v, B w v = 0) → w = 0)

set_option quotPrecheck false
local notation "F" => (finitePart ρ.dual).toSubmodule
local notation "Y" => (joint τ d)
local notation "Xdual" => (joint (dual ρ) (dualLie h))

include ha hw hk hg hx hy

/-- A nondegenerate invariant pairing identifies the second module
with the finite dual of the admissible first module.

Blueprint: harish_chandra.invariant_pairing
-/
theorem dual_of_pairing :
    ∃ e : Representation.Equiv Y Xdual, ∀ w v, (e w).val v = B w v := by
  let p : τ.IntertwiningMap ρ.dual :=
    ⟨B, fun k ↦ LinearMap.ext fun w ↦ LinearMap.ext (hk k w)⟩
  have hf (w : W) : B w ∈ F := by
    obtain ⟨U, hu, hU⟩ := hw.1.1 w
    let i : U.toRepresentation.IntertwiningMap τ := ⟨U.toSubmodule.subtype, fun _ ↦ rfl⟩
    exact ⟨(p.comp i).range _ _, ⟨⟨w, hu⟩, rfl⟩, Module.Finite.range (p.comp i).toLinearMap⟩
  let j : Hom τ d (dual ρ) (dualLie h) :=
    mkHom (B.codRestrict F hf)
      (fun k w ↦ Subtype.ext (LinearMap.ext (hk k w)))
      (fun A w ↦ Subtype.ext (LinearMap.ext (hg A w)))
  have hj : Function.Injective j := by
    intro w u hwu
    apply sub_eq_zero.mp
    apply hy
    intro v
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    exact LinearMap.congr_fun (congrArg Subtype.val hwu) v
  have hs : Function.Surjective j := by
    intro f
    by_contra hn
    obtain ⟨z, hz, hN⟩ := exists_dual_annihilator (contragredient h) (j.range _ _)
      (show f ∉ j.range _ _ from hn)
    obtain ⟨v, hv, _⟩ := finite_double_dual h ha z
    have hv0 : v = 0 := hx v fun w ↦ (hv (j w)).symm.trans (hN _ ⟨w, rfl⟩)
    exact hz (by rw [hv, hv0, map_zero])
  exact ⟨j.ofBijective ⟨hj, hs⟩, fun _ _ ↦ rfl⟩

/-- Transport parabolic evaluation to the contragredient. The evaluation
is characterized on every functional arising from the pairing.

Blueprint: harish_chandra.invariant_pairing
-/
theorem evaluation_of_pairing {L D : Type*} [Monoid L] [AddCommGroup D] [Module ℂ D]
    (i : L →* FreeMonoid (K ⊕ g)) {η : Representation ℂ L D}
    (p : IntertwiningMap ((Y).comp i) η) (hp : ∀ y, (∀ w, p (Y w y) = 0) → y = 0) :
    ∃ δ : IntertwiningMap ((Xdual).comp i) η,
      (∀ f, (∀ w, δ (Xdual w f) = 0) → f = 0) ∧
      ∀ (f : F) y, (∀ x, f.val x = B y x) → δ f = p y := by
  obtain ⟨e, he⟩ := dual_of_pairing h ha hw B hk hg hx hy
  let a := e.symm.toIntertwiningMap
  let b : IntertwiningMap ((Xdual).comp i) ((Y).comp i) :=
    ⟨a.toLinearMap, fun l ↦ a.isIntertwining' (i l)⟩
  refine ⟨p.comp b, fun f hf ↦ ?_, fun f y hfy ↦ ?_⟩
  · apply e.symm.injective
    rw [map_zero]
    apply hp
    intro w
    change p (Y w (a f)) = 0
    rw [← a.isIntertwining]
    exact hf w
  · have hf : f = e y := Subtype.ext (LinearMap.ext fun x ↦ (hfy x).trans (he y x).symm)
    change p (e.symm f) = p y
    rw [hf, e.symm_apply_apply]

end Langlands.HarishChandra
