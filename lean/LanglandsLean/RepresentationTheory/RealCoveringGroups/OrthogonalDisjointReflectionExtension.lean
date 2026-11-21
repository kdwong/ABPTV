import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Prod

/-! # Equivalence of irreducible representations with reflected summands -/

noncomputable section

open Representation

namespace Langlands.RealCoveringGroups

variable {K U V W : Type*} [Group K] [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

private def reflectedPairMap (ρ : Representation ℂ K V) (r : K) (j : U →ₗ[ℂ] V) :
    U × U →ₗ[ℂ] V :=
  j.coprod ((ρ r).comp j)

private def reflectedSubgroupElement (N : Subgroup K) [N.Normal] (r : K) (h : N) : N :=
  ⟨r⁻¹ * (h : K) * r, by
    simpa only [inv_inv] using (inferInstance : N.Normal).conj_mem (h : K) h.property r⁻¹⟩

set_option backward.isDefEq.respectTransparency false in
private theorem reflectedPairMap_subgroup (N : Subgroup K) [N.Normal]
    (ρ : Representation ℂ K V) (τ : Representation ℂ N U) (r : K)
    (j : IntertwiningMap τ (ρ.comp N.subtype)) (h : N) (z : U × U) :
    ρ (h : K) (reflectedPairMap ρ r j.toLinearMap z) =
      reflectedPairMap ρ r j.toLinearMap (τ h z.1, τ (reflectedSubgroupElement N r h) z.2) := by
  let a := reflectedSubgroupElement N r h
  have hra : r * (a : K) = (h : K) * r := by
    change r * (r⁻¹ * (h : K) * r) = _
    simp [← mul_assoc]
  change ρ (h : K) (j z.1 + ρ r (j z.2)) = j (τ h z.1) + ρ r (j (τ a z.2))
  rw [map_add, j.isIntertwining τ (ρ.comp N.subtype) h, j.isIntertwining τ (ρ.comp N.subtype) a]
  change ρ (h : K) (j z.1) + (ρ (h : K) * ρ r) (j z.2) =
    ρ (h : K) (j z.1) + (ρ r * ρ (a : K)) (j z.2)
  rw [← ρ.map_mul (h : K) r, ← ρ.map_mul r (a : K), hra]

set_option backward.isDefEq.respectTransparency false in
private theorem reflectedPairMap_reflection
    (ρ : Representation ℂ K V) (r : K) (hr : r * r = 1)
    (j : U →ₗ[ℂ] V) (z : U × U) :
    ρ r (reflectedPairMap ρ r j z) = reflectedPairMap ρ r j (z.2, z.1) := by
  change ρ r (j z.1 + ρ r (j z.2)) = j z.2 + ρ r (j z.1)
  rw [map_add, ← Module.End.mul_apply (ρ r) (ρ r), ← ρ.map_mul r r, hr, map_one,
    Module.End.one_apply, add_comm]

set_option backward.isDefEq.respectTransparency false in
private theorem reflectedPairMap_bijective (N : Subgroup K) [N.Normal] [Nontrivial U]
    (ρ : Representation ℂ K V) [IsIrreducible ρ] (τ : Representation ℂ N U)
    (r : K) (hr : r * r = 1) (hcos : ∀ k : K, k ∈ N ∨ r⁻¹ * k ∈ N)
    (j : IntertwiningMap τ (ρ.comp N.subtype)) (hj : Function.Injective j)
    (hdis : Disjoint (LinearMap.range j.toLinearMap)
      (LinearMap.range ((ρ r).comp j.toLinearMap))) :
    Function.Bijective (reflectedPairMap ρ r j.toLinearMap) := by
  let F := reflectedPairMap ρ r j.toLinearMap
  have hrr (x : V) : ρ r (ρ r x) = x := by
    change (ρ r * ρ r) x = x
    rw [← ρ.map_mul r r, hr, map_one, Module.End.one_apply]
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    rintro ⟨v, w⟩ h
    change j v + ρ r (j w) = 0 at h
    have hv : j v = 0 := (Submodule.disjoint_def.mp hdis) _ ⟨v, rfl⟩
      ⟨-w, by
        change ρ r (j (-w)) = j v
        rw [map_neg, map_neg]
        exact (eq_neg_iff_add_eq_zero.mpr h).symm⟩
    have hw : ρ r (j w) = 0 := by rwa [hv, zero_add] at h
    have hw' : j w = 0 := by
      have h' := congrArg (ρ r) hw
      rwa [hrr, map_zero] at h'
    exact Prod.ext (hj (hv.trans (map_zero j).symm)) (hj (hw'.trans (map_zero j).symm))
  · let S : Subrepresentation ρ := {
      toSubmodule := F.range
      apply_mem_toSubmodule := fun g _ hx ↦ by
        obtain ⟨z, rfl⟩ := LinearMap.mem_range.mp hx
        rcases hcos g with hg | hg
        · let h : N := ⟨g, hg⟩
          exact ⟨(τ h z.1, τ (reflectedSubgroupElement N r h) z.2),
            (reflectedPairMap_subgroup N ρ τ r j h z).symm⟩
        · let h : N := ⟨r⁻¹ * g, hg⟩
          have he : r * (h : K) = g := mul_inv_cancel_left r g
          let y := (τ h z.1, τ (reflectedSubgroupElement N r h) z.2)
          refine ⟨(y.2, y.1), ?_⟩
          calc
            F (y.2, y.1) = ρ r (F y) := (reflectedPairMap_reflection ρ r hr j.toLinearMap y).symm
            _ = ρ r (ρ (h : K) (F z)) :=
              congrArg (ρ r) (reflectedPairMap_subgroup N ρ τ r j h z).symm
            _ = ρ g (F z) := by
              change (ρ r * ρ (h : K)) (F z) = ρ g (F z)
              rw [← ρ.map_mul r (h : K), he] }
    obtain ⟨v, hv⟩ := exists_ne (0 : U)
    have hS : S ≠ ⊥ := by
      intro h
      have he : j v ∈ S := ⟨(v, 0), by change j v + ρ r (j 0) = _; simp⟩
      rw [h] at he
      exact hv (hj (he.trans (map_zero j).symm))
    have htop : F.range = ⊤ := congrArg Subrepresentation.toSubmodule
      ((eq_bot_or_eq_top S).resolve_left hS)
    exact LinearMap.range_eq_top.mp htop

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 650000 in
/-- Irreducible representations containing the same subgroup type
with disjoint reflected copies are equivalent over the full group.

Blueprint: unitary_shimura.orthogonal_disjoint_reflection_extension
-/
theorem exists_representationEquiv_of_disjoint_reflected_pair
    (N : Subgroup K) [N.Normal] [Nontrivial U]
    (ρ : Representation ℂ K V) [IsIrreducible ρ] (σ : Representation ℂ K W) [IsIrreducible σ]
    (τ : Representation ℂ N U) (r : K) (hr : r * r = 1)
    (hcos : ∀ k : K, k ∈ N ∨ r⁻¹ * k ∈ N)
    (j : IntertwiningMap τ (ρ.comp N.subtype)) (k : IntertwiningMap τ (σ.comp N.subtype))
    (hj : Function.Injective j) (hk : Function.Injective k)
    (hdisj : Disjoint (LinearMap.range j.toLinearMap)
      (LinearMap.range ((ρ r).comp j.toLinearMap)))
    (hdisk : Disjoint (LinearMap.range k.toLinearMap)
      (LinearMap.range ((σ r).comp k.toLinearMap))) :
    ∃ e : Representation.Equiv ρ σ, ∀ u : U, e (j u) = k u := by
  let A := reflectedPairMap ρ r j.toLinearMap
  let B := reflectedPairMap σ r k.toLinearMap
  let a := LinearEquiv.ofBijective A (reflectedPairMap_bijective N ρ τ r hr hcos j hj hdisj)
  let b := LinearEquiv.ofBijective B (reflectedPairMap_bijective N σ τ r hr hcos k hk hdisk)
  let e := a.symm.trans b
  have he (z : U × U) : e (A z) = B z := congrArg b (a.symm_apply_apply z)
  have hN (h : N) (v : V) : e (ρ (h : K) v) = σ (h : K) (e v) := by
    obtain ⟨z, rfl⟩ := a.surjective v
    change e (ρ (h : K) (A z)) = σ (h : K) (e (A z))
    rw [reflectedPairMap_subgroup N ρ τ r j h z, he, he, reflectedPairMap_subgroup N σ τ r k h z]
  have hR (v : V) : e (ρ r v) = σ r (e v) := by
    obtain ⟨z, rfl⟩ := a.surjective v
    change e (ρ r (A z)) = σ r (e (A z))
    rw [reflectedPairMap_reflection ρ r hr j.toLinearMap z, he, he,
      reflectedPairMap_reflection σ r hr k.toLinearMap z]
  refine ⟨Representation.Equiv.mk e (fun g ↦ LinearMap.ext fun v ↦ ?_), fun u ↦ ?_⟩
  · rcases hcos g with hg | hg
    · exact hN ⟨g, hg⟩ v
    · let h : N := ⟨r⁻¹ * g, hg⟩
      have hg' : r * (h : K) = g := mul_inv_cancel_left r g
      change e (ρ g v) = σ g (e v)
      calc
        e (ρ g v) = e (ρ (r * (h : K)) v) := congrArg (fun t : K ↦ e (ρ t v)) hg'.symm
        _ = e (ρ r (ρ (h : K) v)) := congrArg (fun D : Module.End ℂ V ↦ e (D v))
          (ρ.map_mul r (h : K))
        _ = σ r (σ (h : K) (e v)) := by rw [hR, hN h]
        _ = σ (r * (h : K)) (e v) := congrArg (fun D : Module.End ℂ W ↦ D (e v))
          (σ.map_mul r (h : K)).symm
        _ = σ g (e v) := congrArg (fun t : K ↦ σ t (e v)) hg'
  · have h := he (u, 0)
    change e (j u + ρ r (j 0)) = k u + σ r (k 0) at h
    change e (j u) = k u
    simpa only [map_zero, add_zero] using h

end Langlands.RealCoveringGroups
