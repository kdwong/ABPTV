import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneCoverConstruction
import Mathlib.Analysis.Convex.PathConnected

/-! # The rotation generator of the fundamental group of `SL(2, ℝ)` -/

noncomputable section

open MulOpposite Topology

namespace Langlands.RealCoveringGroups

/-- The original matrix rotation from zero to two pi is a based loop
whose homotopy class generates the fundamental group.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem zpowers_sl2_rotation_loop_eq_top :
    let γ := ((Path.segment (0 : ℝ) (2 * Real.pi)).map continuous_sl2Rotation).cast
      sl2Rotation_zero.symm sl2Rotation_two_pi.symm
    let w : FundamentalGroup (RealCoveringGroup.RealSL 2) 1 := Path.Homotopic.Quotient.mk γ
    Subgroup.zpowers w = ⊤ := by
  let p := sl2UniversalCoverProjection
  have hp : IsCoveringMap (p : Sl2UniversalCover → RealCoveringGroup.RealSL 2) :=
    sl2UniversalProjection_isCoveringMap
  have hpq : IsQuotientMap (p : Sl2UniversalCover → RealCoveringGroup.RealSL 2) :=
    hp.isQuotientMap sl2UniversalProjection_surjective
  have hd : IsDiscrete (p.ker : Set Sl2UniversalCover) := by
    change IsDiscrete ((p : Sl2UniversalCover → RealCoveringGroup.RealSL 2) ⁻¹' {1})
    exact isDiscrete_iff_discreteTopology.mpr (hp 1).discreteTopology_fiber
  let q := hpq.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom hd
  let e : p ⁻¹' ({1} : Set (RealCoveringGroup.RealSL 2)) := ⟨1, p.map_one⟩
  let z : p.ker := ⟨sl2UniversalRotation (2 * Real.pi), by
    change p (sl2UniversalRotation (2 * Real.pi)) = 1
    exact (sl2UniversalRotation_proj _).trans sl2Rotation_two_pi⟩
  let Γ : Path (1 : Sl2UniversalCover) z :=
    ((Path.segment (0 : ℝ) (2 * Real.pi)).map continuous_sl2UniversalRotation).cast
      sl2UniversalRotation_zero.symm rfl
  let γ := ((Path.segment (0 : ℝ) (2 * Real.pi)).map continuous_sl2Rotation).cast
    sl2Rotation_zero.symm sl2Rotation_two_pi.symm
  let w : FundamentalGroup (RealCoveringGroup.RealSL 2) 1 := Path.Homotopic.Quotient.mk γ
  let m := q.fundamentalGroupToMulOpposite e
  have hmon : q.isCoveringMap.monodromy w e = (⟨z, z.property⟩ : p ⁻¹' ({1} : Set _)) := by
    apply q.isCoveringMap.monodromy_eq_of_map_eq (Path.Homotopic.Quotient.mk Γ)
    apply congrArg Path.Homotopic.Quotient.mk
    apply Path.ext
    funext t
    exact sl2UniversalRotation_proj _
  have hm : m w = op z := by
    apply (q.fundamentalGroupToMulOpposite_apply_eq_Iff).mpr
    change (z : Sl2UniversalCover) * 1 = _
    rw [mul_one, hmon]
  change Subgroup.zpowers w = ⊤
  apply top_unique
  intro u _
  have hu : p ((m u).unop : Sl2UniversalCover) = 1 := (m u).unop.property
  obtain ⟨n, hn⟩ := (sl2UniversalCoverProjection_kernel_iff _).mp hu
  have he : m u = m (w ^ n) := by
    rw [map_zpow, hm]
    apply MulOpposite.unop_injective
    apply Subtype.ext
    change ((m u).unop : Sl2UniversalCover) = sl2UniversalRotation (2 * Real.pi) ^ n
    rw [hn, sl2UniversalRotation_zpow]
  exact ⟨n, (q.fundamentalGroupToMulOpposite_injective e he).symm⟩

end Langlands.RealCoveringGroups
