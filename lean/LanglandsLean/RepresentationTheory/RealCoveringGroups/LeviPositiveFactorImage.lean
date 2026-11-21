import LanglandsLean.AlgebraicGroups.RootData.SplitCartanLieBasis
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExponentialSubgroupDifferentialImage

/-! # Images of connected positive inducing factors -/

noncomputable section

open LieAlgebra LieAlgebra.IsKilling LieModule
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "Chart" E:arg => 𝓘(ℝ, E)

local instance leviPositiveFactor_minSmoothness : ENat.LEInfty (minSmoothness ℝ 3) :=
  ⟨by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩

local instance leviPositiveFactor_finiteDimensionalLieAlgebra
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace G] [ChartedSpace E G] [Group G] :
    FiniteDimensional ℝ (GroupLieAlgebra (Chart E) G) :=
  inferInstanceAs (FiniteDimensional ℝ E)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- The composite from the connected positive inducing group lands in
the Levi Borel when the factor differential sends the split Cartan and
the normalized positive simple root vectors into the Levi Borel Lie algebra.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem range_comp_connected_positiveInducing_le_of_simpleRootVectors
    {E F J T G H P : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup J] [NormedSpace ℝ J] [CompleteSpace J] [FiniteDimensional ℝ J]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [LieGroup (Chart E) ∞ G] [Group H] [TopologicalSpace H] [ChartedSpace F H]
    [LieGroup (Chart F) ∞ H] [T2Space H]
    [IsKilling ℝ (GroupLieAlgebra (Chart E) G)]
    [Group P] [TopologicalSpace P] [T2Space P] [IsTopologicalGroup P] [ConnectedSpace P]
    [ChartedSpace J P] [LieGroup (Chart J) ∞ P]
    (u : P →* G)
    (B : Subgroup H) [ChartedSpace T B] [LieGroup (Chart T) ∞ B]
    (hUs : ContMDiff (Chart J) (Chart E) ∞ u)
    (hBs : ContMDiff (Chart T) (Chart F) ∞ B.subtype)
    (p : G →* H) (hp : ContMDiff (Chart E) (Chart F) ∞ p)
    (a : LieSubalgebra ℝ (GroupLieAlgebra (Chart E) G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (GroupLieAlgebra (Chart E) G)]
    (b : (rootSystem a).Base)
    (Y : a) (hY : ∀ i : b.support, 0 < i.val.val Y)
    (e f : b.support → GroupLieAlgebra (Chart E) G)
    (t : ∀ i : b.support, IsSl2Triple ((rootSystem a).coroot i : GroupLieAlgebra (Chart E) G)
      (e i) (f i))
    (he : ∀ i : b.support, e i ∈ rootSpace a (i.val.val : a → ℝ))
    (hf : ∀ i : b.support, f i ∈ rootSpace a (-i.val.val :
      LieModule.Weight ℝ a (GroupLieAlgebra (Chart E) G))) :
    let dp := LieGroups.homLieHom p hp
    let dU := LieGroups.homLieHom u hUs
    let dB := LieGroups.homLieHom B.subtype hBs
    dU.toLinearMap.range ≤ a.toSubmodule ⊔
      (⨆ α : {α : a.root // 0 < α.val Y}, (rootSpace a α.val.val).toSubmodule) →
    a ≤ dB.range.comap dp → (∀ i, dp (e i) ∈ dB.range) →
    (p.comp u).range ≤ B := by
  intro dp dU dB hU ha hsimple
  let S := dB.range.comap dp
  have heval (i : a.root) (hi : b.IsPos i) : 0 < i.val Y := by
    refine hi.induction_on_add (p := fun k ↦ 0 < k.val Y)
      (fun k hk ↦ hY ⟨k, hk⟩) ?_
    intro i j k hk hi hj
    have hsum : k.val Y = i.val Y + j.val Y := LinearMap.congr_fun hk Y
    rw [hsum]
    exact add_pos hi (hY ⟨j, hj⟩)
  have hpos (α : {α : a.root // 0 < α.val Y}) :
      (rootSpace a α.val.val).toSubmodule ≤ S.toSubmodule := by
    apply Langlands.RootData.positive_rootSpace_le_of_simpleRootVectors_mem b S e f t he hf hsimple
    let := (rootSystem a).indexNeg
    rcases RootPairing.Base.IsPos.or_neg b α.val with h | h
    · exact h
    · have hneg := heval (-α.val) h
      have hroot : (rootSystem a).root (-α.val) = -(rootSystem a).root α.val := by
        change (rootSystem a).root ((rootSystem a).reflectionPerm α.val α.val) = _
        rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
      have hneg' : 0 < -(α.val.val Y) := by
        change 0 < ((rootSystem a).root (-α.val)) Y at hneg
        rwa [hroot] at hneg
      exact (not_lt_of_ge (neg_nonpos.mpr α.property.le) hneg').elim
  have hUS : dU.toLinearMap.range ≤ S.toSubmodule :=
    hU.trans (sup_le ha (iSup_le hpos))
  apply range_le_subgroup_of_differential_of_connected B hBs (p.comp u) (hp.comp hUs)
  rw [LieGroups.homLieHom_comp u p hUs hp]
  rintro _ ⟨X, rfl⟩
  exact hUS ⟨X, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- The image of the connected positive inducing subgroup lies in
the Levi Borel when the factor differential sends the split Cartan
and the normalized positive simple root vectors into the Levi Borel
Lie algebra.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem map_connected_positiveInducing_le_of_simpleRootVectors
    {E F J T G H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup J] [NormedSpace ℝ J] [CompleteSpace J] [FiniteDimensional ℝ J]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
    [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G] [ChartedSpace E G]
    [LieGroup (Chart E) ∞ G] [Group H] [TopologicalSpace H] [ChartedSpace F H]
    [LieGroup (Chart F) ∞ H] [T2Space H]
    [IsKilling ℝ (GroupLieAlgebra (Chart E) G)]
    (U : Subgroup G) [ChartedSpace J U] [LieGroup (Chart J) ∞ U] [ConnectedSpace U]
    (B : Subgroup H) [ChartedSpace T B] [LieGroup (Chart T) ∞ B]
    (hUs : ContMDiff (Chart J) (Chart E) ∞ U.subtype)
    (hBs : ContMDiff (Chart T) (Chart F) ∞ B.subtype)
    (p : G →* H) (hp : ContMDiff (Chart E) (Chart F) ∞ p)
    (a : LieSubalgebra ℝ (GroupLieAlgebra (Chart E) G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (GroupLieAlgebra (Chart E) G)]
    (b : (rootSystem a).Base)
    (Y : a) (hY : ∀ i : b.support, 0 < i.val.val Y)
    (e f : b.support → GroupLieAlgebra (Chart E) G)
    (t : ∀ i : b.support, IsSl2Triple ((rootSystem a).coroot i : GroupLieAlgebra (Chart E) G)
      (e i) (f i))
    (he : ∀ i : b.support, e i ∈ rootSpace a (i.val.val : a → ℝ))
    (hf : ∀ i : b.support, f i ∈ rootSpace a (-i.val.val :
      LieModule.Weight ℝ a (GroupLieAlgebra (Chart E) G))) :
    let dp := LieGroups.homLieHom p hp
    let dU := LieGroups.homLieHom U.subtype hUs
    let dB := LieGroups.homLieHom B.subtype hBs
    dU.toLinearMap.range ≤ a.toSubmodule ⊔
      (⨆ α : {α : a.root // 0 < α.val Y}, (rootSpace a α.val.val).toSubmodule) →
    a ≤ dB.range.comap dp → (∀ i, dp (e i) ∈ dB.range) →
    U.map p ≤ B := by
  intro dp dU dB hU ha hsimple
  have hqR := range_comp_connected_positiveInducing_le_of_simpleRootVectors
    U.subtype B hUs hBs p hp a b Y hY e f t he hf hU ha hsimple
  rintro _ ⟨x, hx, rfl⟩
  exact hqR ⟨⟨x, hx⟩, rfl⟩

end Langlands.RealCoveringGroups
