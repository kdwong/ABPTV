import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ConjugateParabolic
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.IsCompactFamily
import LanglandsLean.RepresentationTheory.HarishChandra.Duality.CoefficientAverage

/-! # Compact induction and conjugation of the parabolic -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K p l g : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  {A : Splitting e p} {Ω V E : Type*}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
  {ρ : Representation ℂ K V} {τ : Representation ℂ H E}
  {ν : Ω → LieCharacter ℂ l} {d : Ω → l →ₗ⁅ℂ⁆ Module.End ℂ E}
  {σ : Ω → g →ₗ⁅ℂ⁆ Module.End ℂ V} {q : IntertwiningMap (ρ.comp e.i) τ}
  (h : IsCompactFamily P A.j A.r ν d σ q) (k : K)

include h
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1500000 in
/-- Left translation changes the parabolic and preserves the entire family of actions.

Blueprint: harish_chandra.compact_conjugation
-/
theorem IsCompactFamily.conjugate :
    ∃ q' : IntertwiningMap (ρ.comp ((PairEmbedding.inner P k).comp e).i) τ,
      (∀ v, q' v = q (ρ k⁻¹ v)) ∧
      IsCompactFamily P (A.conjugate k).j A.r ν d σ q' := by
  let q' : IntertwiningMap (ρ.comp ((PairEmbedding.inner P k).comp e).i) τ :=
    ⟨q.toLinearMap.comp (ρ k⁻¹),fun a ↦ LinearMap.ext fun v ↦ by
      change q (ρ k⁻¹ (ρ (k * e.i a * k⁻¹) v)) = τ a (q (ρ k⁻¹ v))
      rw [← Module.End.mul_apply,← map_mul,← mul_assoc,inv_mul_cancel_left,map_mul,
        Module.End.mul_apply]
      exact q.isIntertwining _ _ a _⟩
  refine ⟨q',fun _ ↦ rfl,h.compatible,?_,?_,?_⟩
  · intro z Y v
    change q (ρ k⁻¹ (σ z (P.adjoint k (A.j Y)) v)) = action A.r (ν z) (d z) Y (q (ρ k⁻¹ v))
    rw [(h.compatible z).2.1,← Module.End.mul_apply (P.adjoint k⁻¹) (P.adjoint k),
      ← map_mul,inv_mul_cancel,map_one,Module.End.one_apply,h.parabolic]
  · intro v hv
    refine h.separates v fun x ↦ ?_
    have h₀ : q (ρ k⁻¹ (ρ (k*x) v)) = 0 := hv (k*x)
    rwa [← Module.End.mul_apply,← map_mul,inv_mul_cancel_left] at h₀
  · intro f hf
    have hh : IsCompactSection P.group e.i τ (fun x ↦ f (k*x)) := by
      refine ⟨fun a x ↦ ?_,?_,?_⟩
      · have h₀ : f (k * e.i a * k⁻¹ * (k*x)) = τ a (f (k*x)) := hf.equivariant a (k*x)
        rwa [← mul_assoc,inv_mul_cancel_right,mul_assoc] at h₀
      · obtain ⟨W,hW,hf'⟩ := hf.finite
        exact ⟨W,hW,fun x ↦ hf' _⟩
      intro b
      obtain ⟨F,hF⟩ := hf.regular b
      obtain ⟨_,_,h₁⟩ := Jacquet.finite_left_translates (G := P.group) F
      obtain ⟨a,_,ha⟩ := h₁ k
      exact ⟨a,fun x ↦ (ha x).trans (hF _)⟩
    obtain ⟨v,hv⟩ := h.full _ hh
    refine ⟨v,fun x ↦ ?_⟩
    change q (ρ k⁻¹ (ρ x v)) = f x
    rw [← Module.End.mul_apply,← map_mul,hv,mul_inv_cancel_left]

end Langlands.HarishChandra.Parabolic
