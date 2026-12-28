import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactFixing
import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.ClosedImage
import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.GroupEmbedding
import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.CompactReductive

/-! # The reductive closure of a pointwise stabilizer -/

noncomputable section

open Module Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Jacquet

variable {K J V : Type*} [Group K] [Fintype J] {G : ComplexAffineGroup K}
  {Z : J → G.Lie} (M : CompactRealForm G Z)
  [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ K V}

set_option maxHeartbeats 2100000 in
/-- The closure of the compact stabilizer has all the real infinitesimal stabilizers.

Blueprint: harish_chandra.fixing_closure
-/
theorem CompactRealForm.fixing_closure.{w} (h : G.IsRational ρ) (S : Set V) :
    ∃ (H : Type w) (_ : Group H) (Q : ComplexAffineGroup H) (j : GroupEmbedding Q G),
      Q.IsReductive ∧
      (∀ f, j.pull f = 0 ↔ ∀ k, (∀ v ∈ S, ρ (M.a k) v = v) → G.point (M.a k) f = 0) ∧
      (∀ k v, v ∈ S → ρ (j.i k) v = v) ∧
      ∀ X ∈ Submodule.span ℝ (Set.range Z), ∀ T, G.HasDifferential ρ X T →
        (∀ v ∈ S, T v = 0) → ∃ Y, j.di Y = X := by
  obtain ⟨C,hC,hc⟩ := M.compact_fixing h S
  obtain ⟨H,hH,Q,j,q,s,_,hq,hp,hs,hd,hk⟩ :=
    closed_image.{_,_,w} G (M.a.comp C.subtype)
  let e : GroupEmbedding Q G := ⟨j,q,hp,hq⟩
  have ht (f : Q.Coord) : Continuous (fun k ↦ Q.point (s k) f) := by
    obtain ⟨a,rfl⟩ := hq f
    refine ((M.continuous a).comp continuous_subtype_val).congr fun k ↦ ?_
    rw [hp,hs]
    rfl
  have he (f) : q f = 0 ↔ ∀ k, (∀ v ∈ S, ρ (M.a k) v = v) → G.point (M.a k) f = 0 := by
    rw [hk]
    exact ⟨fun hh k h₀ ↦ hh ⟨k,(hc k).mpr h₀⟩,
      fun hh k ↦ hh k.val ((hc k.val).mp k.property)⟩
  refine ⟨H,hH,Q,e,compact_reductive s ht hd,he,?_,?_⟩
  · intro k v hv
    apply sub_eq_zero.mp
    refine (forall_dual_apply_eq_zero_iff ℂ _).mp fun l ↦ ?_
    obtain ⟨a,ha⟩ := h.2 v l
    change ∀ k, G.point k a = l (ρ k v) at ha
    have hf : q (a - algebraMap ℂ G.Coord (l v)) = 0 := by
      refine (he _).mpr fun x hx ↦ ?_
      rw [map_sub,ha,hx v hv,AlgHom.commutes,Algebra.algebraMap_self_apply,sub_self]
    have hz := hp k (a - algebraMap ℂ G.Coord (l v))
    rw [hf,map_zero,map_sub,ha,AlgHom.commutes,Algebra.algebraMap_self_apply] at hz
    rw [map_sub]
    exact hz.symm
  intro X hX T hT hv
  refine (Orbit.differential_range hp hq e.tangent X).mpr fun f hf ↦ ?_
  exact M.fixing_tangent h S hX hT hv f ((he f).mp hf)

end Langlands.HarishChandra.Jacquet
