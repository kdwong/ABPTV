import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.RegularSplitSign
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CartanAdaptedDirections
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CompactSplitReality

/-! # Adapted directions for a real relative root decomposition -/

noncomputable section

open Module LieAlgebra Langlands.RealCoveringGroups
open scoped Classical ComplexConjugate

namespace Langlands.HarishChandra.Parabolic

open Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K J g : Type*} [Group K] [Fintype J] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} {Z : J → P.group.Lie}
  {σ : g →ₗ⋆[ℂ] g}
  {V I : Type*} [AddCommGroup V] [Module ℝ V]
  {D : V →ₗ[ℝ] g} {γ : I → Dual ℝ V}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


set_option maxHeartbeats 2150000 in
/-- Real split weights and an Iwasawa sum supply the adapted directions.

Blueprint: harish_chandra.relative_adapted
-/
theorem HasRelativeWeights.relative_adapted [HasCentralRadical ℂ g]
    (h : HasRelativeWeights D γ)
    (δ : V) (hc : ∀ x y, ⁅D x,D y⁆ = 0)
    (θ : g ≃ₗ⁅ℂ⁆ g) (hθ : ∀ U, θ (P.embedding U) = P.embedding U)
    (ht : ∀ v, θ (D v) = -D v)
    (hs : ∀ X : g, ∃ x y, ∃ Y ∈ positivePart (D δ), ∃ U,
      X = D x + Complex.I • D y + Y + P.embedding U)
    (hi : Function.Involutive θ) (hd : ∀ x, θ x = -x → x ∈ derivedSeries ℂ g 1)
    (M : CompactRealForm P.group Z)
    (hz : ∀ x, P.embedding x ∈ Submodule.span ℂ (Set.range fun j ↦ P.embedding (Z j)))
    (hσ : Function.Involutive σ) (hb : ∀ X Y, σ ⁅X,Y⁆ = ⁅σ X,σ Y⁆)
    (hr : ∀ j, σ (P.embedding (Z j)) = P.embedding (Z j))
    (had : ∀ v k, σ (P.adjoint (M.a k)⁻¹ (D v)) = P.adjoint (M.a k)⁻¹ (D v)) :
    ∃ (I : Type) (_ : Fintype I) (u : I → P.group.Lie) (X : I → g)
      (d a : I → I → I → ℝ) (h : I) (N : CompactRealForm P.group u),
      Set.range N.a = Set.range M.a ∧
      (∀ k : K, ∃ c : I → I → ℂ, (∀ j l, (∑ i, c i j * c i l) = if j = l then 1 else 0) ∧
        ∀ i, P.adjoint k (P.embedding (u i)) = ∑ j, c i j • P.embedding (u j)) ∧
      Casimir.IsAdapted P u X d a h ∧ (∀ i, σ (X i) = X i ∧ θ (X i) = -X i) ∧
      ∀ i, ∃ r : ℝ, 0 ≤ r ∧
        ⁅D δ,X i - P.embedding (u i)⁆ = (r : ℂ) • (X i - P.embedding (u i)) := by
  have hf := split_fixed_algebra δ hc θ hθ ht hs
  have hD (x) : σ (D x) = D x := by
    simpa only [map_one,inv_one,End.one_apply] using had x 1
  obtain ⟨hcomm,ha⟩ := M.compact_split_reality θ hi hf hz hσ hb hr (Set.range D)
    (H := D δ) ⟨δ,rfl⟩ (by rintro _ ⟨v,rfl⟩;exact ht v)
    (by rintro _ ⟨v,rfl⟩;exact had v) (by
      intro X
      obtain ⟨x,y,Y,hY,U,he⟩ := hs X
      exact ⟨_,Submodule.add_mem _ (Submodule.subset_span ⟨x,rfl⟩)
        (Submodule.smul_mem _ Complex.I (Submodule.subset_span ⟨y,rfl⟩)),
        Y,hY,_,hθ U,he⟩)
  exact M.cartan_adapted_directions θ hi hθ (fun x ↦ (hf x).mp) hd hz hσ hb hr ha hcomm
    (ht δ) (hD δ) (fun X hx hx' he ↦
      (h.regular_split_sign δ hc θ hθ ht hs hD X hx hx' he).2)

end Langlands.HarishChandra.Parabolic
