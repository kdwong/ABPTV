import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.AverageSeparation
import LanglandsLean.RepresentationTheory.HarishChandra.Duality.FiniteTranspose
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactRealization

/-! # Nondegeneracy of the normalized compact pairing -/

noncomputable section

open Langlands.RealCoveringGroups
open Representation (IntertwiningMap)
open scoped TensorProduct

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K H V W U E : Type*} [Group H] [Group K]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup U] [Module ℂ U]
  {ρ : Representation ℂ K V} {τ : Representation ℂ K W} {η : Representation ℂ H E}
  {G : ComplexAffineGroup K} (i : H →* K)

/-- Compact Frobenius reciprocity in any realization with full restriction.

Blueprint: harish_chandra.compact_pairing
-/
theorem lift_of_sections (p : IntertwiningMap (ρ.comp i) η)
    (hs : ∀ v, (∀ k, p (ρ k v) = 0) → v = 0)
    (ha : ∀ f, IsCompactSection G i η f → ∃ v, ∀ k, p (ρ k v) = f k)
    {π : Representation ℂ K U} (hr : G.IsRational π) (b : IntertwiningMap (π.comp i) η) :
    ∃ a : π.IntertwiningMap ρ, ∀ u, p (a u) = b u := by
  have hx (u : U) : IsCompactSection G i η (fun k ↦ b (π k u)) := by
    refine ⟨fun x k ↦ ?_, ?_, fun l ↦ hr.2 u (l.comp b.toLinearMap)⟩
    · change b (π (i x * k) u) = η x (b (π k u))
      rw [map_mul, Module.End.mul_apply]
      exact b.isIntertwining _ _ x _
    obtain ⟨T, hu, hT⟩ := hr.1 u
    exact ⟨LinearMap.range (b.toLinearMap.comp T.toSubmodule.subtype),
      inferInstance, fun k ↦ ⟨⟨_, T.apply_mem_toSubmodule k hu⟩, rfl⟩⟩
  choose a he using fun u ↦ ha _ (hx u)
  have ext (x y : V) (h : ∀ k, p (ρ k x) = p (ρ k y)) : x = y := by
    apply sub_eq_zero.mp
    exact hs _ fun k ↦ by rw [map_sub, map_sub, h, sub_self]
  let A : U →ₗ[ℂ] V :=
    { toFun := a
      map_add' u u' := ext _ _ fun k ↦ by simp only [map_add, he]
      map_smul' z u := ext _ _ fun k ↦ by simp only [map_smul, he, RingHom.id_apply] }
  refine ⟨⟨A, fun k ↦ LinearMap.ext fun u ↦ ext _ _ fun x ↦ ?_⟩, fun u ↦ ?_⟩
  · change p (ρ x (a (π k u))) = p (ρ x (ρ k (a u)))
    rw [← Module.End.mul_apply, ← map_mul, he, he, map_mul, Module.End.mul_apply]
  · have h := he u 1
    rw [map_one, map_one, Module.End.one_apply, Module.End.one_apply] at h
    exact h

set_option maxHeartbeats 850000 in
/-- Averaging evaluation against the dual inducing module separates both
spaces of compact sections, even for infinite-dimensional inducing data.

Blueprint: harish_chandra.compact_pairing
-/
theorem compact_pairing {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    {P : HarishChandraPair H g} {d : g →ₗ⁅ℂ⁆ Module.End ℂ E} (h : IsGKModule P η d)
    (hadm : P.group.FiniteMultiplicities η)
    (hi : ∀ f, G.Regular f → P.group.Regular (f ∘ i))
    (hr : G.IsRational ρ) (ht : G.IsRational τ)
    (p : IntertwiningMap (ρ.comp i) η) (p' : IntertwiningMap (τ.comp i) (dual η))
    (hs : ∀ v, (∀ k, p (ρ k v) = 0) → v = 0)
    (hs' : ∀ w, (∀ k, p' (τ k w) = 0) → w = 0)
    (ha : ∀ f, IsCompactSection G i η f → ∃ v, ∀ k, p (ρ k v) = f k)
    (ha' : ∀ f, IsCompactSection G i (dual η) f → ∃ w, ∀ k, p' (τ k w) = f k)
    (Q L : Module.Dual ℂ (W ⊗[ℂ] V))
    (hQ : ∀ w v, Q (w ⊗ₜ[ℂ] v) = (p' w).val (p v))
    (hL : ∀ k t, L ((τ.tprod ρ) k t) = L t)
    (he : ∀ t ∈ (τ.tprod ρ).invariants, L t = Q t) :
    (∀ v, (∀ w, L (w ⊗ₜ[ℂ] v) = 0) → v = 0) ∧
    (∀ w, (∀ v, L (w ⊗ₜ[ℂ] v) = 0) → w = 0) := by
  constructor
  · refine average_separates i hr P.reductive hi (h.1.semisimple P.reductive) p hs Q L hL he ?_
    intro S hS b
    have hπ : G.IsRational S.toRepresentation :=
      hr.in_coordinates S (LinearEquiv.refl ℂ S.toSubmodule)
    obtain ⟨a, hb⟩ := finite_transpose (π := S.toRepresentation) i b
    obtain ⟨j, hj⟩ := lift_of_sections i p' hs' ha' (rational_finite_dual hπ) a
    exact ⟨j, fun f v ↦ by rw [hQ, hj, hb]⟩
  · let s := (TensorProduct.comm ℂ V W).toLinearMap
    obtain ⟨hl, he'⟩ := average_flip Q L hL he
    refine average_separates i ht P.reductive hi ((rational_dual h.1).semisimple P.reductive)
      p' hs' (Q.comp s) (L.comp s) hl he' ?_
    intro S hS b
    have hπ : G.IsRational S.toRepresentation :=
      ht.in_coordinates S (LinearEquiv.refl ℂ S.toSubmodule)
    obtain ⟨a, hb⟩ := finite_transpose_back (π := S.toRepresentation) h hadm i b
    obtain ⟨j, hj⟩ := lift_of_sections i p hs ha (rational_finite_dual hπ) a
    refine ⟨j, fun f w ↦ ?_⟩
    change Q (w ⊗ₜ[ℂ] j f) = _
    rw [hQ, hj, hb]

end Langlands.HarishChandra.Parabolic
