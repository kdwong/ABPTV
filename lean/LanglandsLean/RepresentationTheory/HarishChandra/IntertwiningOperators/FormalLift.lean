import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactDefect
import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.CompactPairing
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.FormalHom

/-! # Compact Frobenius reciprocity for formal morphisms -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module Representation

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K p l g E V W : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {P : HarishChandraPair K g} {ρ : Representation ℂ K V}
  {κ : Representation ℂ K W} {τ : Representation ℂ H E}
  {i : H →* K} {q : IntertwiningMap (κ.comp i) τ}
  {σ : ℂ → g →ₗ⁅ℂ⁆ End ℂ V} {δ : ℂ → g →ₗ⁅ℂ⁆ End ℂ W}
  {ν : ℂ → LieCharacter ℂ l} {d : ℂ → l →ₗ⁅ℂ⁆ End ℂ E}
  {j : p →ₗ⁅ℂ⁆ g} {r : p →ₗ⁅ℂ⁆ l}

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Compact Frobenius reciprocity lifts all coefficient identities at once.

Blueprint: harish_chandra.formal_lift
-/
theorem IsCompactFamily.formal_lift (h : IsCompactFamily P j r ν d δ q)
    (hs : ∀ X, ∃ Y Z, X = j Y + P.embedding Z)
    (hv : ∀ t, IsGKModule P ρ (σ t))
    {F : ℕ → IntertwiningMap (ρ.comp i) τ}
    (hf : IsFormalHom (fun t ↦ (σ t).comp j) (fun t ↦ action r (ν t) (d t)) F) :
    ∃ T : ℕ → IntertwiningMap ρ κ, IsFormalHom σ δ T ∧ ∀ n v, q (T n v) = F n v := by
  choose T ht using fun n ↦ lift_of_sections i q h.separates h.full (hv 0).1 (F n)
  have hc (X : g) (k : K) (v : V) (n : ℕ) (t : ℂ) :
      κ k (T n (σ t X v)) = T n (σ t (P.adjoint k X) (ρ k v)) := by
    rw [← (T n).isIntertwining,(hv t).2.1]
  have hd (X : g) (k : K) (v : V) (n : ℕ) (t : ℂ) :
      κ k (δ t X (T n v)) = δ t (P.adjoint k X) (T n (ρ k v)) := by
    rw [(h.compatible t).2.1,(T n).isIntertwining]
  have hk (Z : P.group.Lie) (v : V) (n : ℕ) (t : ℂ) :=
    compact_differential_map (hv t) (h.compatible t) (T n) Z v
  refine ⟨T,⟨fun X v ↦ sub_eq_zero.mp ?_,fun n X v ↦ sub_eq_zero.mp ?_⟩,ht⟩
  · refine vanishing_of_compact_evaluation ρ κ j hs q.toLinearMap h.separates
      (fun Y w ↦ T 0 ((σ 1 Y - σ 0 Y) w) - (δ 1 Y - δ 0 Y) (T 0 w)) ?_ ?_ ?_ ?_ X v
    · intro A B w
      simp only [map_add,LinearMap.sub_apply,LinearMap.add_apply,map_sub]
      abel
    · intro A k w
      simp only [LinearMap.sub_apply,map_sub,hc,hd]
    · intro Z w
      simp only [LinearMap.sub_apply,map_sub,hk,sub_self]
    · intro Y w
      change q (_ - _) = 0
      rw [map_sub,ht,LinearMap.sub_apply (δ 1 _),map_sub,h.parabolic,h.parabolic,ht]
      exact hf.leading Y w
  · refine vanishing_of_compact_evaluation ρ κ j hs q.toLinearMap h.separates
      (fun Y w ↦ T n (σ 0 Y w) + T (n+1) ((σ 1 Y - σ 0 Y) w) -
        (δ 0 Y (T n w) + (δ 1 Y - δ 0 Y) (T (n+1) w))) ?_ ?_ ?_ ?_ X v
    · intro A B w
      simp only [map_add,LinearMap.sub_apply,LinearMap.add_apply,map_sub]
      abel
    · intro A k w
      simp only [LinearMap.sub_apply,map_sub,map_add,hc,hd]
    · intro Z w
      simp only [LinearMap.sub_apply,map_sub,hk,sub_self]
    · intro Y w
      change q (_ - _) = 0
      rw [map_sub,map_add,ht,ht,map_add,h.parabolic,ht,LinearMap.sub_apply (δ 1 _),
        map_sub,h.parabolic,h.parabolic,ht]
      exact sub_eq_zero.mpr (hf.2 n Y w)

end Langlands.HarishChandra.Parabolic
