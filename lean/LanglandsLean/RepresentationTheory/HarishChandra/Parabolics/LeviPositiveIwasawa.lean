import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.LeviPositiveProjection
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.PositiveIwasawa
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.PositivePreimage
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RegularParabolic
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RestrictCartan

/-! # The integral split grading on the Levi -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module
open scoped Classical

namespace Langlands.HarishChandra.Parabolic

variable {H K l g : Type*} [Group H] [Group K]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {Q : HarishChandraPair H l} {P : HarishChandraPair K g}
  {e : PairEmbedding Q P} {p q : Type*} [LieRing p] [LieAlgebra ℂ p]
  [LieRing q] [LieAlgebra ℂ q] {A : Splitting e p} {B : Splitting e q} {a : l}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {V I : Type*} [AddCommGroup V] [Module ℝ V]
  {D : V →ₗ[ℝ] l} {γ : I → Dual ℝ V}

local notation "S" => Submodule.span ℂ (Set.range D)

set_option maxHeartbeats 2450000 in
/-- The Levi radical, integral grading, and normalizing property descend from the ambient sum.

Blueprint: harish_chandra.levi_positive_iwasawa
-/
theorem Opposite.levi_positive_iwasawa (ho : Opposite A B a)
    (h : HasRelativeWeights D γ) (hc : ∀ x y, ⁅D x,D y⁆ = 0)
    (θ : g ≃ₗ⁅ℂ⁆ g) (hθ : Function.Involutive θ)
    (hf : ∀ x, θ x = x ↔ ∃ U, P.embedding U = x)
    (ha : θ (e.b a) = -e.b a) (ht : ∀ v, θ (e.b (D v)) = -e.b (D v))
    (hz : ∀ x ∈ center ℂ l, θ (e.b x) = -e.b x → ∀ k, Q.adjoint k x = x)
    {T : l} (hT : T ∈ S)
    {N : Set l} (hp : positivePart (e.b T) = Submodule.span ℂ (A.positiveDirections a ∪ e.b '' N))
    (hn : ∀ X : g, X ≠ 0 → ∀ r : ℝ, 0 < r → ⁅e.b T,X⁆ = (r : ℂ) • X →
      ∃ n : ℕ, 0 < n ∧ (r : ℂ) = (n : ℂ))
    (hs : ∀ X : g, ∃ Z ∈ S, ∃ Y ∈ positivePart (e.b T), ∃ C, X = e.b Z + Y + P.embedding C) :
    ∃ (M : LieSubalgebra ℂ l) (F : Finset l),
      Submodule.span ℂ (Set.range M.incl) = Submodule.span ℂ N ∧
      Osborne.IsIwasawa Q M.incl S T F ∧ ∀ X ∈ S, X ∈ M.incl.range.normalizer := by
  have := Q.finite
  obtain ⟨φ,hi,he,hk⟩ := restrict_cartan (e := e)
    (fun X ↦ by rw [ho.centralizer];simp only [eq_comm]) A.compact_intersection θ hθ hf ha
  have ht' (v) : φ (D v) = -D v := e.faithful (by rw [he,ht,map_neg])
  have hz' (x) (hx : x ∈ center ℂ l) (hx' : φ x = -x) : ∀ k, Q.adjoint k x = x :=
    hz x hx (by rw [← he,hx',map_neg])
  have hu : positivePart T = Submodule.span ℂ N := by
    ext X
    rw [← positive_preimage e.faithful (h.complex_semisimple T hT),
      ho.positive_levi_intersection hp]
  let M : LieSubalgebra ℂ l :=
    { toSubmodule := positivePart T
      lie_mem' := fun hx hy ↦ positivePart_lie (Or.inr hx) hy }
  have hm : LinearMap.range M.incl.toLinearMap = positivePart T := by
    ext X
    exact ⟨by rintro ⟨Y,rfl⟩;exact Y.property,fun hx ↦ ⟨⟨X,hx⟩,rfl⟩⟩
  have hn' (X : l) (hx : X ≠ 0) (r : ℝ) (hr : 0 < r) (hw : ⁅T,X⁆ = (r : ℂ) • X) :
      ∃ n : ℕ, 0 < n ∧ (r : ℂ) = (n : ℂ) :=
    hn (e.b X) (fun h ↦ hx (e.faithful (h.trans (map_zero _).symm))) r hr
      (by rw [← e.b.map_lie,hw,map_smul])
  obtain ⟨⟨F,hF⟩,hf'⟩ := h.positive_iwasawa hc φ hi hk ht' hT hz' hm hn' (by
    rw [hu]
    exact ho.levi_positive_sum hp S hs)
  refine ⟨M,F,?_,hF,hf'⟩
  change Submodule.span ℂ (LinearMap.range M.incl.toLinearMap : Set l) = _
  rw [Submodule.span_eq,hm,hu]

end Langlands.HarishChandra.Parabolic
