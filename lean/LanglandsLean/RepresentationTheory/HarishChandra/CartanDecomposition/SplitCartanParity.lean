import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.SplitCartan
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.CompactFormRestriction
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.DerivedKilling
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The signs of the split adjoint action on the derived algebra -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module LieAlgebra

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Jacquet

variable {ι U W K J g : Type*}
  [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]
  {R : RootPairing ι ℝ U W} {Δ : R.Base}
  [Group K] [LieRing g] [LieAlgebra ℂ g] [Fintype J]
  {P : HarishChandraPair K g} {Z : J → P.group.Lie}

variable (S : SplitCartan P Δ Z)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1350000 in
/-- Differentiating compact stability gives the mixed bracket inclusion.

Blueprint: unitary_shimura.split_cartan_parity
-/
theorem SplitCartan.compact_bracket {V : g} (hv : V ∈ S.p) (Y : P.group.Lie) :
    ⁅V,P.embedding Y⁆ ∈ S.p ⊓ (derivedSeries ℂ g 1).toSubmodule := by
  constructor
  · rw [← lie_skew]
    apply S.p.neg_mem
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S.p _).mp fun f hf ↦ ?_
    obtain ⟨a,ha,he⟩ := P.differential Y V f
    have hz : a = 0 := by
      apply S.compact.dense_points
      intro k
      rw [ha,map_zero]
      exact (S.p.mem_dualAnnihilator f).mp hf _ (S.stable k V hv)
    rw [hz,map_zero] at he
    exact he.symm
  · change ⁅V,P.embedding Y⁆ ∈ derivedSeries ℂ g 1
    rw [derivedSeries_def,derivedSeriesOfIdeal_succ,derivedSeriesOfIdeal_zero]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top V) (LieSubmodule.mem_top _)

/-- A common vector in the two summands is zero on the derived ideal.

Blueprint: unitary_shimura.split_cartan_parity
-/
theorem SplitCartan.compact_disjoint [HasCentralRadical ℂ g] :
    Disjoint (LinearMap.range P.embedding.toLinearMap)
      (S.p ⊓ (derivedSeries ℂ g 1).toSubmodule) := by
  have := P.finite
  apply Submodule.disjoint_def.mpr
  rintro V ⟨Y,hy⟩ ⟨hp,hd⟩
  apply Osborne.derived_separation V hd
  intro X
  obtain ⟨U,W,hw,rfl⟩ := S.decompose X
  have he : killingForm ℂ g (P.embedding U) V = 0 := by
    rw [killingForm,LieModule.traceForm_comm]
    exact S.orthogonal _ hp U
  rw [map_add,LinearMap.add_apply,he,zero_add,← hy]
  exact S.orthogonal _ hw Y

end Langlands.RealCoveringGroups.StandardIntegral
