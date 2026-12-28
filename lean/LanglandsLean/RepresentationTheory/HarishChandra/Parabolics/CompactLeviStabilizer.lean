import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.StabilizerVanishing

/-! # Complex compact Levi and Zariski density from the real compact stabilizer -/

noncomputable section

open Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Jacquet.CompactRealForm

variable {K H L J g l : Type*} [Group K] [Group H] [Group L] [Fintype J]
  [LieRing g] [LieAlgebra ℂ g] [LieRing l] [LieAlgebra ℂ l]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l}
  {Z : J → P.group.Lie} (M : CompactRealForm P.group Z)
  {e : PairEmbedding Q P} {r : L →* H} {a : l}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1800000 in
/-- A single equality for the real compact stabilizer gives both density and all components.

Blueprint: harish_chandra.compact_levi_stabilizer
-/
theorem levi_stabilizer (hf : ∀ h, Q.adjoint h a = a)
    {σ : g →ₗ⋆[ℂ] g} (hs : ∀ u, σ (P.adjoint (M.a u)⁻¹ (e.b a)) = P.adjoint (M.a u)⁻¹ (e.b a))
    (he : Set.range (e.i.comp r) = {k | k ∈ Set.range M.a ∧ P.adjoint k (e.b a) = e.b a}) :
    (∀ k, ∃ u, M.a u = e.i (r k)) ∧
    (∀ f : Q.group.Coord, (∀ k, Q.group.point (r k) f = 0) → f = 0) ∧
    ∀ k, P.adjoint k (e.b a) = e.b a → ∃ h, k = e.i h := by
  have hp (f : P.group.Coord) (h : ∀ k, P.group.point (e.i (r k)) f = 0)
      (z) (hz : P.adjoint z (e.b a) = e.b a) : P.group.point z f = 0 := by
    refine M.stabilizer_vanishing P.rational {e.b a} (σ := σ) ?_ f ?_ z ?_
    · rintro _ (rfl : _ = _)
      exact hs
    · intro k hk
      have hm : M.a k ∈ Set.range (e.i.comp r) := by
        rw [he]
        exact ⟨⟨k,rfl⟩,hk (e.b a) (Set.mem_singleton _)⟩
      obtain ⟨l,hl⟩ := hm
      rw [← hl]
      exact h l
    · rintro _ (rfl : _ = _)
      exact hz
  refine ⟨fun k ↦ ?_,fun f h ↦ ?_,fun k hk ↦ ?_⟩
  · have hm : e.i (r k) ∈ Set.range (e.i.comp r) := ⟨k,rfl⟩
    rw [he] at hm
    exact hm.1
  · obtain ⟨F,rfl⟩ := e.closed f
    apply Q.group.separates
    intro k
    rw [map_zero,e.point]
    exact hp F (fun k ↦ by rw [← e.point,h]) _ (by rw [e.equivariant,hf])
  · apply Exists.imp (fun h he ↦ Eq.symm he)
    refine (e.toGroup.mem_range k).mpr ?_
    intro f h
    change e.pull f = 0 at h
    exact hp f (fun t ↦ by rw [← e.point,h,map_zero]) _ hk

end Langlands.HarishChandra.Jacquet.CompactRealForm
