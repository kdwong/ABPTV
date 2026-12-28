import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CartanCentre
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.IntegralSplitPairs
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.SplitSemisimplicity
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CartanWallRank

/-! # Infinitesimal Iwasawa data from an integral split grading -/

noncomputable section

open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical ComplexConjugate

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g}
  {V I : Type*} [AddCommGroup V] [Module ℝ V]
  {D : V →ₗ[ℝ] g} {γ : I → Dual ℝ V}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


variable {u : Type*} [LieRing u] [LieAlgebra ℂ u] {i : u →ₗ⁅ℂ⁆ g} {H : g}

local notation "S" => Submodule.span ℂ (Set.range D)

set_option maxHeartbeats 1950000 in
/-- The same construction applies to the ambient Lie algebra and to a Levi.

Blueprint: harish_chandra.positive_iwasawa
-/
theorem HasRelativeWeights.positive_iwasawa (h : HasRelativeWeights D γ)
    (hc : ∀ x y, ⁅D x,D y⁆ = 0)
    (θ : g ≃ₗ⁅ℂ⁆ g) (hθ : Function.Involutive θ)
    (hf : ∀ x, θ x = x ↔ ∃ U, P.embedding U = x)
    (ht : ∀ v, θ (D v) = -D v) (hH : H ∈ S)
    (hz : ∀ x ∈ center ℂ g, θ x = -x → ∀ k, P.adjoint k x = x)
    (hi : LinearMap.range i.toLinearMap = positivePart H)
    (hn : ∀ X : g, X ≠ 0 → ∀ r : ℝ, 0 < r → ⁅H,X⁆ = (r : ℂ) • X →
      ∃ n : ℕ, 0 < n ∧ (r : ℂ) = (n : ℂ))
    (hs : ∀ X : g, ∃ A ∈ S, ∃ Y ∈ positivePart H, ∃ U, X = A + Y + P.embedding U) :
    (∃ B : Finset g, Osborne.IsIwasawa P i S H B) ∧
    ∀ X ∈ S, X ∈ i.range.normalizer := by
  have := P.finite
  have ha (X) (hx : X ∈ S) (Y) (hy : Y ∈ S) : ⁅X,Y⁆ = 0 := by
    obtain ⟨x,y,rfl⟩ := complex_span_parts hx
    obtain ⟨v,w,rfl⟩ := complex_span_parts hy
    simp only [add_lie,lie_add,smul_lie,lie_smul,hc,smul_zero,add_zero]
  have hp (X) (hx : X ∈ S) : θ X = -X := by
    obtain ⟨x,y,rfl⟩ := complex_span_parts hx
    rw [map_add,map_smul,ht,ht,smul_neg,neg_add]
  obtain ⟨B,hB,hp'⟩ := Osborne.integral_split_pairs θ hθ hf (hp H hH) hi hn
  have hu (Y) : Y ∈ positivePart H ↔ ∃ v, i v = Y := by rw [← hi];rfl
  refine ⟨⟨B,?_,?_,?_,?_,ha,h.complex_semisimple,hB,hp'⟩,?_⟩
  · intro Z hZ
    exact (sup_le_sup_right (le_sup_right :
      LinearMap.range P.embedding.toLinearMap ≤ LinearMap.range i.toLinearMap ⊔
        LinearMap.range P.embedding.toLinearMap) P.adjoint.invariants)
      (Osborne.cartan_centre θ hθ hf hz Z hZ)
  · intro X
    obtain ⟨A,hA,Y,hY,U,rfl⟩ := hs X
    obtain ⟨v,rfl⟩ := (hu Y).mp hY
    exact ⟨v,U,A,hA,by rw [add_assoc,add_comm]⟩
  · exact fun A hA ↦ cartan_wall_compact θ (fun Z ↦ (hf _).mpr ⟨Z,rfl⟩) (hp A hA)
  · exact fun A hA Y ↦ Osborne.split_orthogonal_radical (ha H hH A hA) ((hu _).mpr ⟨Y,rfl⟩)
  intro X hx
  rw [LieSubalgebra.mem_normalizer_iff]
  intro Y hy
  exact (hu _).mp (positivePart_lie (Or.inl (ha H hH X hx)) ((hu _).mpr hy))

end Langlands.HarishChandra.Parabolic
