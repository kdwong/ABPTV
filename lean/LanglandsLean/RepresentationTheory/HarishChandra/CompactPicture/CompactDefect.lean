import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.IsCompactFamily

/-! # Detecting Lie algebra equivariance by evaluation -/

noncomputable section

open Langlands.RealCoveringGroups Module Representation

namespace Langlands.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K p g V W E : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup E] [Module ℂ E] {P : HarishChandraPair K g}
  {ρ : Representation ℂ K V} {τ : Representation ℂ K W}

/-- Equivariance for the compact group implies equivariance for its differential.

Blueprint: harish_chandra.compact_defect
-/
theorem compact_differential_map {σ : g →ₗ⁅ℂ⁆ End ℂ V} {δ : g →ₗ⁅ℂ⁆ End ℂ W}
    (h : IsGKModule P ρ σ) (h' : IsGKModule P τ δ)
    (T : IntertwiningMap ρ τ) (Z : P.group.Lie) (v : V) :
    T (σ (P.embedding Z) v) = δ (P.embedding Z) (T v) := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro f
  obtain ⟨a,ha,he⟩ := h.2.2 Z v (f.comp T.toLinearMap)
  obtain ⟨b,hb,hf⟩ := h'.2.2 Z (T v) f
  have eq : a = b := P.group.separates fun k ↦ by
    rw [ha,hb,LinearMap.comp_apply,IntertwiningMap.toLinearMap_apply,T.isIntertwining]
  rw [map_sub,← hf,← eq,he]
  exact sub_self _

/-- A compact covariant family of linear maps vanishes if killed on
the compact algebra and if its restriction to the parabolic evaluates to zero.

Blueprint: harish_chandra.compact_defect
-/
theorem vanishing_of_compact_evaluation (ρ : Representation ℂ K V)
    (τ : Representation ℂ K W) (j : p → g)
    (hs : ∀ X, ∃ Y Z, X = j Y + P.embedding Z) (q : W →ₗ[ℂ] E)
    (hi : ∀ w, (∀ k, q (τ k w) = 0) → w = 0)
    (D : g → V → W) (ha : ∀ X Y v, D (X+Y) v = D X v + D Y v)
    (hc : ∀ X k v, τ k (D X v) = D (P.adjoint k X) (ρ k v))
    (hk : ∀ Z v, D (P.embedding Z) v = 0)
    (hp : ∀ Y v, q (D (j Y) v) = 0) (X : g) (v : V) : D X v = 0 := by
  apply hi
  intro k
  obtain ⟨Y,Z,he⟩ := hs (P.adjoint k X)
  rw [hc,he,ha,hk,add_zero,hp]

end Langlands.HarishChandra
