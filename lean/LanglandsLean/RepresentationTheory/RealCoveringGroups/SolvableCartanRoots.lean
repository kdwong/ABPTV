import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.AdjacentRootBrackets
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SolvableRootExclusion
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ClosedRootSetCartanElement

/-!
# A positive chamber containing a solvable differential image

The Lie subalgebra is the actual range of the given smooth homomorphism.
The integrated rank-one family excludes opposite root spaces, and the
root-addition theorem and regular Cartan element give the positive chamber.
-/

noncomputable section

open LieAlgebra LieModule
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "S₂" => RealCoveringGroup.RealSL 2
local notation "I₂" => 𝓘(ℝ, ℝ × ℝ × ℝ)

set_option maxHeartbeats 1800000 in
/-- A solvable differential image containing the splitting Cartan is
contained in the Cartan plus the positive root spaces for a regular
original Cartan element, provided the prescribed rank-one family integrates.

Blueprint: unitary_shimura.borel_cartan_comparison
-/
theorem exists_regular_cartan_differential_range_le_positiveRootSpaces
    {EB HB B EG HG G : Type*}
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [CompleteSpace EB] [TopologicalSpace HB]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [TopologicalSpace HG]
    {IB : ModelWithCorners ℝ EB HB} {IG : ModelWithCorners ℝ EG HG}
    [Group B] [TopologicalSpace B] [ChartedSpace HB B] [LieGroup IB ∞ B]
    [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
    [BoundarylessManifold IB B] [BoundarylessManifold IG G]
    [T2Space B] [T2Space G] [Group.IsSolvable B]
    [ENat.LEInfty (minSmoothness ℝ 3)]
    [FiniteDimensional ℝ (GroupLieAlgebra IG G)]
    [HasCentralRadical ℝ (GroupLieAlgebra IG G)]
    (a : LieSubalgebra ℝ (GroupLieAlgebra IG G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (GroupLieAlgebra IG G)]
    (f : a.root → S₂ →* G) (hf : ∀ α, ContMDiff I₂ IG ∞ (f α))
    (hfn : ∀ α, f α ≠ 1)
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G)
    (hφ : ∀ α (X : GroupLieAlgebra I₂ S₂),
      LieGroups.homLieDifferential (I := I₂) (J := IG) (f α) X =
        φ α (sl2TangentLieEquiv X))
    (hE : ∀ α, φ α sl2E ∈ rootSpace a (α.1 : a → ℝ))
    (hF : ∀ α, φ α sl2F ∈ rootSpace a (-(α.1 : a → ℝ)))
    (i : B →* G) (hi : ContMDiff IB IG ∞ i)
    (ha : a.toSubmodule ≤
      (LieGroups.homLieDifferential (I := IB) (J := IG) i).toLinearMap.range) :
    ∃ H : a, (∀ α : a.root, α.1 H ≠ 0) ∧
      (LieGroups.homLieDifferential (I := IB) (J := IG) i).toLinearMap.range ≤
        a.toSubmodule ⊔
          (⨆ α : {α : a.root // 0 < α.1 H},
            (rootSpace a (α.1.1 : a → ℝ)).toSubmodule) := by
  classical
  let b := (LieGroups.homLieHom (I := IB) (J := IG) i hi).range
  let A : Finset a.root := Finset.univ.filter fun α ↦
    (rootSpace a (α.1 : a → ℝ)).toSubmodule ≤ b.toSubmodule
  have hmem (α : a.root) : α ∈ A ↔
      (rootSpace a (α.1 : a → ℝ)).toSubmodule ≤ b.toSubmodule := by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
  have hadd : ∀ α ∈ A, ∀ β ∈ A, ∀ γ,
      (α.1 : a → ℝ) + (β.1 : a → ℝ) = (γ.1 : a → ℝ) → γ ∈ A := by
    intro α hα β hβ γ hγ
    exact (hmem γ).mpr (rootSpace_le_lieSubalgebra_of_add a b α β γ hγ
      ((hmem α).mp hα) ((hmem β).mp hβ))
  have hopp : ∀ α ∈ A, ∀ β ∈ A, (α.1 : a → ℝ) ≠ -(β.1 : a → ℝ) := by
    intro α hα β hβ heq
    have hβeq : (β.1 : a → ℝ) = -(α.1 : a → ℝ) := by
      funext x
      have hx := congrFun heq x
      change α.1 x = -(β.1 x) at hx
      change β.1 x = -(α.1 x)
      linarith only [hx]
    have hneg : (rootSpace a (-(α.1 : a → ℝ))).toSubmodule ≤ b.toSubmodule := by
      rw [← hβeq]
      exact (hmem β).mp hβ
    exact not_opposite_rootSpaces_le_solvable_differential_range a (α.1 : a → ℝ)
      (f α) (hf α) (hfn α) (φ α) (hφ α) (hE α) (hF α) i hi
      ⟨(hmem α).mp hα, hneg⟩
  obtain ⟨H, hHpos, hHreg⟩ := exists_regular_cartan_pos_of_closedRootSet a A hadd hopp
  refine ⟨H, hHreg, ?_⟩
  change b.toSubmodule ≤ _
  have hdim (α : a.root) : Module.finrank ℝ (rootSpace a (α.1 : a → ℝ)) = 1 :=
    (finrank_rootSpace_and_le_derivedSeries_of_hasCentralRadical a (α.1 : a → ℝ)
      (a.isNonZero_coe_root α) α.1.genWeightSpace_ne_bot).1
  rw [lieSubalgebra_eq_cartan_sup_iSup_rootSpace a hdim b ha]
  refine sup_le_sup_left (iSup_le fun α ↦ ?_) _
  let β : {α : a.root // 0 < α.1 H} :=
    ⟨α.1, hHpos α.1 ((hmem α.1).mpr α.2)⟩
  exact le_iSup (fun β : {α : a.root // 0 < α.1 H} ↦
    (rootSpace a (β.1.1 : a → ℝ)).toSubmodule) β

end Langlands.RealCoveringGroups
