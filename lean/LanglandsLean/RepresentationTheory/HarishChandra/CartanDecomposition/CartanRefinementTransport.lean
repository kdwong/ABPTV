import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.CartanRefinement
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CompactForm

/-! # Carry the positive system and the adapted directions by a Lie automorphism -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra

open Jacquet Casimir

variable {s g u I : Type*} [LieRing g] [LieAlgebra ℂ g] [LieRing u] [LieAlgebra ℂ u]
  {i : u →ₗ⁅ℂ⁆ g}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The normalizing Lie algebra is transported with the radical.

Blueprint: harish_chandra.cartan_refinement_transport
-/
theorem transport_normalizer (θ : g ≃ₗ⁅ℂ⁆ g) {X : g} (h : X ∈ i.range.normalizer) :
    θ X ∈ (θ.toLieHom.comp i).range.normalizer := by
  rw [LieSubalgebra.mem_normalizer_iff] at h ⊢
  rintro _ ⟨Y,rfl⟩
  obtain ⟨Z,hZ⟩ := h (i Y) ⟨Y,rfl⟩
  refine ⟨Z,?_⟩
  change θ (i Z) = ⁅θ X,θ (i Y)⁆
  rw [← θ.map_lie]
  exact congrArg θ hZ

variable [LieRing s] [LieAlgebra ℂ s] [FiniteDimensional ℂ s]
  {j : s →ₗ⁅ℂ⁆ g} {t : LieSubalgebra ℂ s} [t.IsCartanSubalgebra] {H : t} {B : I → t}

/-- The abstract positive system and root restrictions are unchanged by transport.

Blueprint: harish_chandra.cartan_refinement_transport
-/
theorem Jacquet.IsCartanRefinement.transport (h : IsCartanRefinement j t H i B)
    (θ : g ≃ₗ⁅ℂ⁆ g) :
    IsCartanRefinement (θ.toLieHom.comp j) t H (θ.toLieHom.comp i) B := by
  refine ⟨h.regular,fun Y ↦ ?_,fun X Y ↦ ?_,fun X Y ↦ ?_,fun y X ↦ ?_⟩
  · obtain ⟨X,hX⟩ := h.positive Y
    exact ⟨X,congrArg θ hX⟩
  · obtain ⟨Z,hZ⟩ := h.stable X Y
    exact ⟨Z,(θ.map_lie _ _).symm.trans (congrArg θ hZ)⟩
  · obtain ⟨Z,hZ⟩ := h.normalizes X Y
    exact ⟨Z,(θ.map_lie _ _).symm.trans (congrArg θ hZ)⟩
  obtain ⟨Z,hZ⟩ := h.split y X
  exact ⟨Z,(θ.map_lie _ _).symm.trans (congrArg θ hZ)⟩

variable {K : Type*} [Group K] [Fintype I] {P : HarishChandraPair K g}
  {z : I → P.group.Lie} {X : I → g} {d a : I → I → I → ℝ} {r : I}

/-- Orthogonal bracket tables are retained with the same scalars.

Blueprint: harish_chandra.cartan_refinement_transport
-/
theorem Casimir.IsAdapted.transport (h : IsAdapted P z X d a r)
    (θ : g ≃ₗ⁅ℂ⁆ g) (hk : ∀ U, θ (P.embedding U) = P.embedding U) :
    IsAdapted P z (fun i ↦ θ (X i)) d a r := by
  refine ⟨h.compact,fun i j ↦ ?_,h.skew,h.diagonal,fun i ↦ ?_⟩
  · have he := congrArg θ (h.mixed i j)
    simpa only [θ.map_lie,hk,map_sum,map_smul] using he
  rcases h.grading i with hi|⟨hi,ha|ha⟩
  · exact Or.inl hi
  · exact Or.inr ⟨hi,Or.inl ha⟩
  exact Or.inr ⟨hi,Or.inr (by rw [ha,map_zero])⟩

end Langlands.HarishChandra
