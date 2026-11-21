import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicEndpointParity

/-! # Algebraic Cartan integers from tangent root and coroot comparisons

These comparisons derive the integer pairing rather than assuming it. They apply
in particular to the original real Lie root system and its algebraic characters.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local instance pairingComparisonOver (T : Grp (Over (Spec R))) :
    T.X.left.Over (Spec R) := ⟨T.X.hom⟩
local instance pairingComparisonGrpObj (T : Grp (Over (Spec R))) :
    GrpObj (T.X.left.asOver (Spec R)) := T.grp
local instance pairingComparisonSmooth (T : Grp (Over (Spec R))) [h : Smooth T.X.hom] :
    Smooth (T.X.left ↘ Spec R) := h
local instance pairingComparisonTopology (T : Grp (Over (Spec R))) :
    TopologicalSpace (S ⟶ T.X) := realPointsTopology T.X.left
local instance pairingComparisonCharts (T : Grp (Over (Spec R)))
    [IsAffine T.X.left] [Smooth T.X.hom] :
    ChartedSpace (Fin (realPointsDimension T.X.left) → ℝ) (S ⟶ T.X) :=
  realPointsChartedSpace T.X.left
local notation "Chart" T:arg => 𝓘(ℝ, Fin (realPointsDimension (Over.left (Grp.X T))) → ℝ)
local notation "Tangent" T:arg => GroupLieAlgebra (Chart T) (S ⟶ Grp.X T)
local instance pairingComparisonLieGroup (T : Grp (Over (Spec R)))
    [IsAffine T.X.left] [Smooth T.X.hom] :
    LieGroup (Chart T) ∞ (S ⟶ T.X) := realPoints_lieGroup T.X.left

variable (T : Grp (Over (Spec R))) [IsAffine T.X.left] [Smooth T.X.hom]
    {I X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (Q : RootPairing I ℝ X Y) [Q.IsCrystallographic]
    (e : Tangent T →ₗ[ℝ] Y) (α β : I)
    (χ : CharacterGroup R T) (c : CocharacterGroup R T)
    (hχd : ∀ v, characterTangentFunctional T χ v = Q.toLinearMap (Q.root α) (e v))
    (hcd : e (mfderiv 𝓘(ℝ, ℝ) (Chart T) (cocharacterRealMap c)
      (1 : ℝˣ) (1 : ℝ)) = Q.coroot β)

include e hχd hcd in
set_option backward.isDefEq.respectTransparency false in
/-- Matching the differentials of an algebraic character and cocharacter to a
root and coroot determines their algebraic composition exponent. -/
theorem character_cocharacter_eq_zpow_pairingIn_of_tangent_comparisons :
    c.hom.hom ≫ χ.hom.hom =
      (𝟙 (multiplicativeGroup R)) ^ (Q.pairingIn ℤ α β) := by
  let : Smooth (T.X.left ↘ Spec R) := ‹Smooth T.X.hom›
  apply character_cocharacter_pair_eq_zpow_of_differential T χ c
  rw [← characterRealValue_mvfderiv_eq_mfderiv T χ]
  change characterTangentFunctional T χ
    (mfderiv 𝓘(ℝ, ℝ) (Chart T) (cocharacterRealMap c) (1 : ℝˣ) (1 : ℝ)) = _
  rw [hχd, hcd]
  exact (Q.algebraMap_pairingIn ℤ α β).symm

include e hχd hcd in
set_option backward.isDefEq.respectTransparency false in
/-- An already specified algebraic composition exponent equals the real root
system's integral Cartan integer, as a consequence of tangent comparisons. -/
theorem algebraic_pairing_eq_pairingIn_of_tangent_comparisons
    (m : ℤ) (hm : c.hom.hom ≫ χ.hom.hom = (𝟙 (multiplicativeGroup R)) ^ m) :
    m = Q.pairingIn ℤ α β := by
  have hn := character_cocharacter_eq_zpow_pairingIn_of_tangent_comparisons
    T Q e α β χ c hχd hcd
  let u : ℝˣ := Units.mk0 2 (by norm_num)
  have hp := characterRealUnit_cocharacterRealMap_of_eq_zpow χ c m hm u
  have hq := characterRealUnit_cocharacterRealMap_of_eq_zpow χ c _ hn u
  apply zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num)
  have hv := congrArg (fun v : ℝˣ ↦ (v : ℝ)) (hp.symm.trans hq)
  simpa [Units.val_zpow_eq_zpow_val, u] using hv

end Langlands.RealCoveringGroups

