import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GradedGraph
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CompactNegativeStability

/-! # Opposite parabolic projections and the Cartan involution -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

variable {H K l g : Type*} [Group H] [Group K]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  {Q : HarishChandraPair H l} {P : HarishChandraPair K g}
  {e : PairEmbedding Q P} {p q : Type*} [LieRing p] [LieAlgebra ℂ p]
  [LieRing q] [LieAlgebra ℂ q] {A : Splitting e p} {B : Splitting e q} {a : l}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Commutation on both eigenspaces, including the disconnected compact components.

Blueprint: harish_chandra.opposite_cartan_transport
-/
theorem compact_commutes [HasCentralRadical ℂ g] (θ : g ≃ₗ⁅ℂ⁆ g) (hi : Function.Involutive θ)
    (hθ : ∀ U, θ (P.embedding U) = P.embedding U)
    (hk : ∀ x, θ x = x → ∃ U, P.embedding U = x)
    (hd : ∀ x, θ x = -x → x ∈ derivedSeries ℂ g 1) (k X) :
    θ (P.adjoint k X) = P.adjoint k (θ X) := by
  obtain ⟨hs,_,hn⟩ := compact_negative_stability θ hi hθ hk hd
  obtain ⟨U,Y,hY,rfl⟩ := hs X
  obtain ⟨V,_,hv⟩ := P.equivariant k U
  rw [map_add,map_add,map_add,hθ,hY,map_add,map_neg,← hv,hθ,hn k Y hY]

/-- The graph of the initial projection is sent into the opposite graph.

Blueprint: harish_chandra.opposite_cartan_transport
-/
theorem Opposite.transport_parabolic (ho : Opposite A B a)
    (θ : g ≃ₗ⁅ℂ⁆ g) (φ : l ≃ₗ⁅ℂ⁆ l)
    (he : ∀ X, e.b (φ X) = θ (e.b X)) (ht : θ (e.b a) = -e.b a) (X : p) :
    ∃ Y, B.j Y = θ (A.j X) ∧ B.r Y = φ (A.r X) := by
  apply (ho.symm.isGradedBy _ _).mpr
  rw [he,← map_sub,map_neg,← ht]
  exact positivePart_map θ.toLieHom ((ho.isGradedBy.projection X _).mp rfl)

private theorem transport_radical_mem (ho : Opposite A B a)
    (θ : g ≃ₗ⁅ℂ⁆ g) (φ : l ≃ₗ⁅ℂ⁆ l)
    (he : ∀ X, e.b (φ X) = θ (e.b X)) (ht : θ (e.b a) = -e.b a)
    (Z : g) (hz : Z ∈ Submodule.span ℂ (A.positiveDirections a)) :
    θ Z ∈ Submodule.span ℂ (B.positiveDirections (-a)) := by
  rw [← ho.radical_range] at hz
  obtain ⟨X,hX⟩ := hz
  change A.j X.val = Z at hX
  obtain ⟨Y,hY,hY'⟩ := ho.transport_parabolic θ φ he ht X.val
  have hh : B.r Y = 0 := by rw [hY',show A.r X.val = 0 from X.property,map_zero]
  rw [← ho.symm.radical_range,← hX,← hY]
  exact ⟨⟨Y,hh⟩,rfl⟩

/-- The positive radical in the original presentation maps onto the opposite radical.

Blueprint: harish_chandra.opposite_cartan_transport
-/
theorem Opposite.transport_radical (ho : Opposite A B a)
    (θ : g ≃ₗ⁅ℂ⁆ g) (hi : Function.Involutive θ) (φ : l ≃ₗ⁅ℂ⁆ l)
    (he : ∀ X, e.b (φ X) = θ (e.b X)) (ht : θ (e.b a) = -e.b a) :
    (Submodule.span ℂ (A.positiveDirections a)).map θ.toLinearMap =
      Submodule.span ℂ (B.positiveDirections (-a)) := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr
    (fun Z hz ↦ transport_radical_mem ho θ φ he ht Z hz)) fun Z hz ↦ ?_
  have ht' : θ (e.b (-a)) = -e.b (-a) := by rw [map_neg,map_neg,ht]
  have h := transport_radical_mem ho.symm θ φ he ht' Z hz
  rw [neg_neg] at h
  exact ⟨θ Z,h,hi Z⟩

end Langlands.HarishChandra.Parabolic
