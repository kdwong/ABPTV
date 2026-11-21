import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootParameters
import LieGroups.HomomorphismDifferential
import TauCeti.Geometry.Lie.AutomaticSmoothness

/-!
# Independence of the Lie algebra of an embedded subgroup

The Lie algebra of an embedded subgroup is the image of its inclusion
differential. Two finite-dimensional real Lie structures on the same
topological subgroup give the same image in the prescribed ambient Lie
algebra. This identifies the split Cartan obtained from the compact
extension with the split Cartan obtained from the Borel factorization.

Home node: `unitary_shimura.notation`.
-/

noncomputable section

open Topology
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local instance {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] :
    LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)

set_option backward.isDefEq.respectTransparency false in
/-- A smooth embedded homomorphism with image equal to the given subgroup
has differential range equal to the subgroup's Lie algebra. -/
theorem IsSubgroupLieAlgebra.toSubmodule_eq_range_of_isEmbedding
    {E E₁ E₂ G T : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [FiniteDimensional ℝ E₂]
    {S : Subgroup G} [ChartedSpace E₁ S] [LieGroup 𝓘(ℝ, E₁) ∞ S]
    [Group T] [TopologicalSpace T] [ChartedSpace E₂ T] [LieGroup 𝓘(ℝ, E₂) ∞ T]
    {a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)}
    (ha : IsSubgroupLieAlgebra (I := 𝓘(ℝ, E)) (IS := 𝓘(ℝ, E₁)) S a)
    (j : T →* G) (hj : IsEmbedding j) (hrange : j.range = S) :
    a.toSubmodule =
      (LieGroups.homLieDifferential (I := 𝓘(ℝ, E₂)) (J := 𝓘(ℝ, E)) j).toLinearMap.range := by
  let I := 𝓘(ℝ, E)
  let I₁ := 𝓘(ℝ, E₁)
  let I₂ := 𝓘(ℝ, E₂)
  let j' : T →* S := j.codRestrict S (fun t ↦ by rw [← hrange]; exact ⟨t, rfl⟩)
  have hj' : Function.Bijective j' := by
    refine ⟨fun x y h ↦ hj.injective (congrArg Subtype.val h), ?_⟩
    intro x
    have hx : (x : G) ∈ j.range := by rw [hrange]; exact x.property
    obtain ⟨t, ht⟩ := hx
    exact ⟨t, Subtype.ext ht⟩
  let e := MulEquiv.ofBijective j' hj'
  have he : S.subtype.comp e.toMonoidHom = j := rfl
  have hei : j.comp e.symm.toMonoidHom = S.subtype := by
    ext x
    change (e (e.symm x) : G) = x
    rw [e.apply_symm_apply]
  have hc : Continuous e :=
    IsEmbedding.subtypeVal.continuous_iff.mpr (show Continuous j from hj.continuous)
  have hci : Continuous e.symm := hj.continuous_iff.mpr
    (show Continuous (j.comp e.symm.toMonoidHom) by rw [hei]; exact continuous_subtype_val)
  have hs : ContMDiff I₂ I₁ ∞ e :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom e hc
  have hsi : ContMDiff I₁ I₂ ∞ e.symm :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom e.symm hci
  have hjs : ContMDiff I₂ I ∞ j := by
    rw [← he]
    exact ha.1.comp hs
  have hcomp₁ := LieGroups.homLieDifferential_comp
    (I := I₁) (J := I₂) (L := I) e.symm.toMonoidHom j hsi hjs
  have hcomp₂ := LieGroups.homLieDifferential_comp
    (I := I₂) (J := I₁) (L := I) e.toMonoidHom S.subtype hs ha.1
  rw [hei] at hcomp₁
  rw [he] at hcomp₂
  rw [← ha.2.2]
  change (LieGroups.homLieDifferential (I := I₁) (J := I) S.subtype).toLinearMap.range =
    (LieGroups.homLieDifferential (I := I₂) (J := I) j).toLinearMap.range
  apply le_antisymm
  · rintro x ⟨v, rfl⟩
    exact ⟨LieGroups.homLieDifferential (I := I₁) (J := I₂) e.symm.toMonoidHom v,
      (DFunLike.congr_fun hcomp₁ v).symm⟩
  · rintro x ⟨v, rfl⟩
    exact ⟨LieGroups.homLieDifferential (I := I₂) (J := I₁) e.toMonoidHom v,
      (DFunLike.congr_fun hcomp₂ v).symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- Two finite-dimensional real Lie charts on a subgroup with its
inherited topology determine the same Lie subalgebra of the ambient group. -/
theorem IsSubgroupLieAlgebra.eq_of_same_subgroup
    {E E₁ E₂ G : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [FiniteDimensional ℝ E₂]
    {S : Subgroup G}
    [ChartedSpace E₁ S] [LieGroup 𝓘(ℝ, E₁) ∞ S]
    [ChartedSpace E₂ S] [LieGroup 𝓘(ℝ, E₂) ∞ S]
    {a b : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)}
    (ha : IsSubgroupLieAlgebra (I := 𝓘(ℝ, E)) (IS := 𝓘(ℝ, E₁)) S a)
    (hb : IsSubgroupLieAlgebra (I := 𝓘(ℝ, E)) (IS := 𝓘(ℝ, E₂)) S b) : a = b := by
  apply LieSubalgebra.toSubmodule_injective
  exact (ha.toSubmodule_eq_range_of_isEmbedding (E₂ := E₂)
    S.subtype IsEmbedding.subtypeVal S.range_subtype).trans hb.2.2

end Langlands.RealCoveringGroups
