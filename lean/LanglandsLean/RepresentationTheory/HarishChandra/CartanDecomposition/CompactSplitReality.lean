import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.SplitCompactGeneration
import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.CompactRealSpan

/-! # Reality of the Cartan involution and compact group action -/

noncomputable section

open Module LieAlgebra Langlands.RealCoveringGroups
open scoped ComplexConjugate

namespace Langlands.HarishChandra.Jacquet

open Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K J g : Type*} [Group K] [Fintype J] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} {Z : J → P.group.Lie}
  (M : CompactRealForm P.group Z) {σ : g →ₗ⋆[ℂ] g}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


set_option maxHeartbeats 1200000 in
/-- Commutation on the simple generators implies commutation on all of the Lie algebra.

Blueprint: harish_chandra.compact_split_reality
-/
theorem CompactRealForm.compact_split_reality
    (θ : g ≃ₗ⁅ℂ⁆ g) (hi : Function.Involutive θ)
    (hf : ∀ x, θ x = x ↔ ∃ U, P.embedding U = x)
    (hz : ∀ x, P.embedding x ∈ Submodule.span ℂ (Set.range fun j ↦ P.embedding (Z j)))
    (hσ : Function.Involutive σ) (hb : ∀ X Y, σ ⁅X,Y⁆ = ⁅σ X,σ Y⁆)
    (hr : ∀ j, σ (P.embedding (Z j)) = P.embedding (Z j))
    (S : Set g) {H : g} (hH : H ∈ S)
    (ht : ∀ x ∈ S, θ x = -x)
    (had : ∀ x ∈ S, ∀ k, σ (P.adjoint (M.a k)⁻¹ x) = P.adjoint (M.a k)⁻¹ x)
    (hs : ∀ X, ∃ Y ∈ Submodule.span ℂ S, ∃ Z ∈ positivePart H, ∃ W, θ W = W ∧ X = Y + Z + W) :
    (∀ x, σ (θ x) = θ (σ x)) ∧
    ∀ k x, σ (P.adjoint (M.a k) x) = P.adjoint (M.a k) (σ x) := by
  have he (x) (hx : x ∈ S) : σ x = x := by
    simpa only [map_one,inv_one,End.one_apply] using had x hx 1
  let U := Set.range fun j ↦ P.embedding (Z j)
  have hu (x) (hx : θ x = x) : x ∈ Submodule.span ℂ U := by
    obtain ⟨Y,rfl⟩ := (hf x).mp hx
    exact hz Y
  constructor
  · refine commute_on_split_compact θ hi (ht _ hH) S hs hH θ.toLinearMap
      θ.map_lie σ hb (fun x hx ↦ ?_) U hu ?_
    · change σ (θ x) = θ (σ x)
      rw [ht x hx,map_neg,he x hx,ht x hx]
    rintro _ ⟨j,rfl⟩
    change σ (θ (P.embedding (Z j))) = θ (σ (P.embedding (Z j)))
    rw [(hf _).mpr ⟨_,rfl⟩,hr,(hf _).mpr ⟨_,rfl⟩]
  intro k
  refine commute_on_split_compact θ hi (ht _ hH) S hs hH (P.adjoint (M.a k))
    (P.map_lie _) σ hb (fun x hx ↦ ?_) U hu ?_
  · rw [he x hx]
    simpa only [map_inv,inv_inv] using had x hx k⁻¹
  rintro _ ⟨j,rfl⟩
  rw [hr]
  exact ((compact_span_iff hz θ hf hσ hr _).mp
    (M.adjoint_span hz k _ (Submodule.subset_span ⟨j,rfl⟩))).1

end Langlands.HarishChandra.Jacquet
