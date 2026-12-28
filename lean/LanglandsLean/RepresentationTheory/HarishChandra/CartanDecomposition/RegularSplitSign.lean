import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.SplitAndFixed
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.PositiveSplitSquare
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RelativeWeights

/-! # Sign on the noncompact centralizer of a regular split element -/

noncomputable section

open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical ComplexConjugate

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g}
  {σ : g →ₗ⋆[ℂ] g}
  {V I : Type*} [AddCommGroup V] [Module ℝ V]
  {D : V →ₗ[ℝ] g} {γ : I → Dual ℝ V}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


variable (δ : V) (hc : ∀ x y, ⁅D x,D y⁆ = 0)
    (θ : g ≃ₗ⁅ℂ⁆ g) (hθ : ∀ U, θ (P.embedding U) = P.embedding U)
    (ht : ∀ v, θ (D v) = -D v)
    (hs : ∀ X : g, ∃ x y, ∃ Y ∈ positivePart (D δ), ∃ U,
      X = D x + Complex.I • D y + Y + P.embedding U)

include hc hθ ht hs

/-- The fixed algebra is the embedded compact algebra.

Blueprint: harish_chandra.regular_split_sign
-/
theorem split_fixed_algebra (X) : θ X = X ↔ ∃ U, P.embedding U = X := by
  refine ⟨fun hx ↦ ?_,by rintro ⟨U,rfl⟩;exact hθ U⟩
  obtain ⟨x,y,Y,hY,U,he⟩ := hs X
  exact ⟨U,((split_and_fixed θ (ht δ)
    (by rw [lie_add,hc,lie_smul,hc,smul_zero,add_zero])
    (by rw [map_add,ht,map_smul,ht,smul_neg,neg_add]) hY (hθ U) he).1 hx).symm⟩

/-- The negative part of the centralizer lies in the complexified split space.

Blueprint: harish_chandra.regular_split_sign
-/
theorem negative_split_centralizer (X) (hx : θ X = -X) (he : ⁅D δ,X⁆ = 0) :
    ∃ x y, X = D x + Complex.I • D y := by
  obtain ⟨x,y,Y,hY,U,h⟩ := hs X
  exact ⟨x,y,(split_and_fixed θ (ht δ)
    (by rw [lie_add,hc,lie_smul,hc,smul_zero,add_zero])
    (by rw [map_add,ht,map_smul,ht,smul_neg,neg_add]) hY (hθ U) h).2 hx he⟩

/-- A real negative centralizer element is a real split element and has nonnegative square.

Blueprint: harish_chandra.regular_split_sign
-/
theorem HasRelativeWeights.regular_split_sign (h : HasRelativeWeights D γ)
    (hr : ∀ v, σ (D v) = D v)
    (X) (hx : θ X = -X) (hx' : σ X = X) (he : ⁅X,D δ⁆ = 0) :
    (∃ v, X = D v) ∧ 0 ≤ (killingForm ℂ g X X).re := by
  have := P.finite
  obtain ⟨x,y,hy⟩ := negative_split_centralizer δ hc θ hθ ht hs X hx
    (by rw [← lie_skew,he,neg_zero])
  rw [hy,map_add,hr,map_smulₛₗ,hr,Complex.conj_I,neg_smul] at hx'
  have h₀ : Complex.I • D y = 0 := by
    have hz := eq_neg_iff_add_eq_zero.mp (add_left_cancel hx'.symm)
    rw [← two_smul ℂ] at hz
    exact (smul_eq_zero.mp hz).resolve_left two_ne_zero
  rw [h₀,add_zero] at hy
  refine ⟨⟨x,hy⟩,?_⟩
  rw [hy]
  by_cases hn : ∃ Y : g, ⁅D x,Y⁆ ≠ 0
  · obtain ⟨r,hr',he'⟩ := positive_split_square _ (h.real_spectrum x) hn
    rw [he',Complex.ofReal_re]
    exact hr'.le
  push Not at hn
  have hz : ad ℂ g (D x) = 0 := LinearMap.ext hn
  change 0 ≤ (LinearMap.trace ℂ g ((ad ℂ g (D x)).comp (ad ℂ g (D x)))).re
  rw [hz,LinearMap.comp_zero,map_zero,Complex.zero_re]

end Langlands.HarishChandra.Parabolic
