import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RestrictedInterior
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.SplitVariables

/-! # A regular split direction has a translate in the open chamber -/

noncomputable section

open RootPairing TauCeti Module

namespace Langlands.RealCoveringGroups.StandardIntegral

variable {ι X Y : Type*} [Finite ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {R : RootPairing ι ℝ X Y} [R.IsRootSystem]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1450000 in
/-- A translate in the closed chamber by maximizing a regular weight.

Blueprint: unitary_shimura.regular_to_interior
-/
theorem translate_to_closed_chamber (b : R.Base) (x : Dual ℝ X) :
    ∃ w : R.weylGroup, ∀ i ∈ b.support, 0 ≤ (x.comp (R.weylGroupRootRep w)) (R.root i) := by
  classical
  have := RootPairing.finite_weylGroup R
  let _ := Fintype.ofFinite R.weylGroup
  let y := b.toCoweightBasis.constr ℝ (fun _ ↦ (1 : ℝ))
  let μ := R.toPerfPair.symm y
  have hm (i : b.support) : R.coroot' i μ = 1 := by
    change R.toPerfPair μ (R.coroot i) = 1
    rw [show R.toPerfPair μ = y from R.toPerfPair.apply_symm_apply y,← b.toCoweightBasis_apply i]
    exact Basis.constr_basis _ _ _ _
  obtain ⟨w,_,hw⟩ := Finset.exists_max_image Finset.univ
    (fun w : R.weylGroup ↦ x (w • μ)) ⟨1,Finset.mem_univ _⟩
  refine ⟨w,fun i hi ↦ ?_⟩
  have h := hw (w * RootPairing.weylGroup.ofIdx R i) (Finset.mem_univ _)
  rw [mul_smul] at h
  change x (w • R.reflection i μ) ≤ x (w • μ) at h
  rw [R.reflection_apply,hm ⟨i,hi⟩,one_smul,smul_sub,map_sub,sub_le_self_iff] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1450000 in
/-- A translate in the open chamber by maximizing a regular weight.

Blueprint: unitary_shimura.regular_to_interior
-/
theorem regular_to_interior (b : R.Base) {x : Dual ℝ X} (hx : ∀ i, x (R.root i) ≠ 0) :
    ∃ w : R.weylGroup, ∀ i ∈ b.support, 0 < (x.comp (R.weylGroupRootRep w)) (R.root i) := by
  obtain ⟨w,hw⟩ := translate_to_closed_chamber b x
  refine ⟨w,fun i hi ↦ ?_⟩
  have h := hw i hi
  change 0 < x (w • R.root i)
  refine lt_of_le_of_ne h (Ne.symm ?_)
  rw [R.weylGroup_apply_root]
  exact hx _

end Langlands.RealCoveringGroups.StandardIntegral
