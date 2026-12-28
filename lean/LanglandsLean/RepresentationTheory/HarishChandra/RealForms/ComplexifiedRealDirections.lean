import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.CompactPairRealForm
import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.RealDirectionsSpan

/-! # Real directions of the given complexified pair -/

noncomputable section

open scoped Manifold ContDiff TensorProduct

namespace Langlands.RealCoveringGroups

open HarishChandra HarishChandra.Jacquet

variable {E H J : Type*} {C : Type} [Fintype J]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group C] [TopologicalSpace C] [ChartedSpace H C] [LieGroup I ∞ C]
  [BoundarylessManifold I C] [T2Space C] [CompactSpace C]

variable {EG HG U : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group U] [TopologicalSpace U] [ChartedSpace HG U] [LieGroup IG ∞ U]
  {i : C →* U} (A : ComplexifiedPair (IC := I) (IG := IG) i)
  (Y : J → GroupLieAlgebra I C) (hy : Submodule.span ℝ (Set.range Y) = ⊤)

set_option maxHeartbeats 1800000 in
/-- The real compact group acts on the real Lie algebra and the compact
directions span the complex compact Lie algebra.

Blueprint: unitary_shimura.complexified_real_directions
-/
theorem ComplexifiedPair.real_directions :
    Submodule.span ℂ (Set.range fun j ↦ A.lie ((1 : ℂ) ⊗ₜ[ℝ] Y j)) = ⊤ ∧
    (∀ j, A.pair.embedding (A.lie ((1 : ℂ) ⊗ₜ[ℝ] Y j)) ∈
      Set.range fun X : GroupLieAlgebra IG U ↦ (1 : ℂ) ⊗ₜ[ℝ] X) ∧
    ∀ k, ∀ X ∈ Set.range (fun x : GroupLieAlgebra IG U ↦ (1 : ℂ) ⊗ₜ[ℝ] x),
      A.pair.adjoint ((A.analyticForm Y hy).a k) X ∈
        Set.range fun x : GroupLieAlgebra IG U ↦ (1 : ℂ) ⊗ₜ[ℝ] x := by
  refine ⟨?_,fun j ↦ ⟨_,(A.embedding (Y j)).symm⟩,?_⟩
  · let W := Submodule.span ℂ (Set.range fun j ↦ A.lie ((1 : ℂ) ⊗ₜ[ℝ] Y j))
    let V := W.comap A.lie.toLinearMap
    have h₀ : Submodule.span ℝ (Set.range Y) ≤
        (V.restrictScalars ℝ).comap (TensorProduct.mk ℝ ℂ (GroupLieAlgebra I C) 1) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j,rfl⟩
      exact (show A.lie ((1 : ℂ) ⊗ₜ[ℝ] Y j) ∈ W from Submodule.subset_span ⟨j,rfl⟩)
    have h₁ : ⊤ ≤ V := by
      rw [← real_directions_span,Submodule.span_le]
      rintro _ ⟨v,rfl⟩
      exact h₀ (show v ∈ Submodule.span ℝ (Set.range Y) by rw [hy]; exact Submodule.mem_top)
    refine top_unique fun Z _ ↦ ?_
    obtain ⟨v,rfl⟩ := A.lie.surjective Z
    exact h₁ (show v ∈ (⊤ : Submodule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I C)) from Submodule.mem_top)
  rintro k _ ⟨x,rfl⟩
  change C at k
  exact ⟨LieGroups.lieAdjoint (I := IG) (i k) x,(A.adjoint k ((1 : ℂ) ⊗ₜ[ℝ] x)).symm⟩

end Langlands.RealCoveringGroups
