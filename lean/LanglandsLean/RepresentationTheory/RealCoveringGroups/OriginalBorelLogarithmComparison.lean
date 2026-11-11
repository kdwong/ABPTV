import LanglandsLean.RepresentationTheory.RealCoveringGroups.VectorCharacterRootDifferential

/-!
# The original Borel logarithms from their actual Cartan differentials

The original Borel Lie image is the original Cartan plus its positive
generalized root spaces. The actual vector-character differentials
vanish on those root spaces, so comparison on the full original Cartan
gives the literal original logarithm identity on every component.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open LieAlgebra LieModule Topology
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local instance originalBorelLogComparisonRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
/-- The original smooth logarithms agree in their original full Cartan
coordinates if their actual differentials agree on the original Cartan.
Vanishing on every positive generalized root space is derived in the
proof from the original character and actual Borel inclusion.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem originalBorel_vectorCharacters_eq_of_cartan_differentials
    {EB HB B L V W A : Type*}
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [CompleteSpace EB]
    [FiniteDimensional ℝ EB] [TopologicalSpace HB]
    (IB : ModelWithCorners ℝ EB HB)
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [ChartedSpace HB B] [LieGroup IB ∞ B] [BoundarylessManifold IB B] [T2Space B]
    [Finite (B ⧸ Subgroup.connectedComponentOfOne B)]
    [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (R : B →* Aˣ) (hR : ContMDiff IB 𝓘(ℝ, A) ∞ R)
    (hRd : Function.Injective (LieGroups.homLieDifferential
      (I := IB) (J := 𝓘(ℝ, A)) R))
    (j : GroupLieAlgebra IB B →ₗ⁅ℝ⁆ L) (hj : Function.Injective j)
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] (H : a)
    (himage : j.toLinearMap.range = a.toSubmodule ⊔
      (⨆ α : {α : a.root // 0 < α.1 H},
        (rootSpace a (α.1.1 : a → ℝ)).toSubmodule))
    (f : B →* Multiplicative V) (g : B →* Multiplicative W)
    (hf : ContMDiff IB 𝓘(ℝ, V) ∞ (fun x ↦ (f x).toAdd))
    (hg : ContMDiff IB 𝓘(ℝ, W) ∞ (fun x ↦ (g x).toAdd))
    (e : W ≃L[ℝ] V)
    (hcartan : ∀ X : GroupLieAlgebra IB B, j X ∈ a →
      mfderiv IB 𝓘(ℝ, V) (fun x ↦ (f x).toAdd) 1 X =
        e (mfderiv IB 𝓘(ℝ, W) (fun x ↦ (g x).toAdd) 1 X)) :
    ∀ b : B, (f b).toAdd = e (g b).toAdd := by
  let D₁ : GroupLieAlgebra IB B →L[ℝ] V := mfderiv IB 𝓘(ℝ, V) (fun x ↦ (f x).toAdd) 1
  let D₂ : GroupLieAlgebra IB B →L[ℝ] W := mfderiv IB 𝓘(ℝ, W) (fun x ↦ (g x).toAdd) 1
  let D : GroupLieAlgebra IB B →ₗ[ℝ] V :=
    (D₁ - e.toContinuousLinearMap.comp D₂).toLinearMap
  have hD (X Y : GroupLieAlgebra IB B) : D ⁅X, Y⁆ = 0 := by
    change D₁ ⁅X, Y⁆ - e (D₂ ⁅X, Y⁆) = 0
    have hf0 : D₁ ⁅X, Y⁆ = 0 :=
      vectorCharacter_mfderiv_lie_eq_zero IB R hR hRd f hf X Y
    have hg0 : D₂ ⁅X, Y⁆ = 0 :=
      vectorCharacter_mfderiv_lie_eq_zero IB R hR hRd g hg X Y
    rw [hf0, hg0, map_zero, sub_zero]
  have ha : a.toSubmodule ≤ j.toLinearMap.range := by
    rw [himage]
    exact le_sup_left
  have hroot (α : {α : a.root // 0 < α.1 H}) :
      (rootSpace a (α.1.1 : a → ℝ)).toSubmodule ≤ j.toLinearMap.range := by
    rw [himage]
    exact (le_iSup (fun β : {β : a.root // 0 < β.1 H} ↦
      (rootSpace a (β.1.1 : a → ℝ)).toSubmodule) α).trans le_sup_right
  obtain ⟨Y, hY⟩ := ha H.property
  let K := D.ker.map j.toLinearMap
  have hKa : a.toSubmodule ≤ K := by
    intro X hX
    obtain ⟨Z, hZ⟩ := ha hX
    refine ⟨Z, ?_, hZ⟩
    change D₁ Z - e (D₂ Z) = 0
    exact sub_eq_zero.mpr (hcartan Z (hZ ▸ hX))
  have hKr (α : {α : a.root // 0 < α.1 H}) :
      (rootSpace a (α.1.1 : a → ℝ)).toSubmodule ≤ K := by
    intro X hX
    obtain ⟨Z, hZ⟩ := hroot α hX
    refine ⟨Z, ?_, hZ⟩
    apply linearCharacter_eq_zero_of_ambient_rootSpace D hD j hj a H Y hY
      (α.1.1 : a → ℝ) α.property.ne' Z
    exact hZ ▸ hX
  have hK : j.toLinearMap.range ≤ K := by
    rw [himage]
    exact sup_le hKa (iSup_le hKr)
  have hDz (X : GroupLieAlgebra IB B) : D X = 0 := by
    obtain ⟨Y, hY, heq⟩ := hK (show j X ∈ j.toLinearMap.range from ⟨X, rfl⟩)
    have hyx : Y = X := hj heq
    exact hyx ▸ hY
  apply smooth_vectorCharacter_coordinates_eq_of_mfderiv_eq IB f g hf hg e
  ext X
  have h := hDz X
  change D₁ X - e (D₂ X) = 0 at h
  exact sub_eq_zero.mp h

end Langlands.RealCoveringGroups
