import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanDecomposition
import Mathlib.Algebra.Lie.InvariantForm

/-!
# Central radical from a negative invariant form

Home node: unitary_shimura.compact_lie_central_radical.
The terminating derived series of a solvable ideal is the existing
ambient ideal derived series. Negative invariance makes each preceding
term central. The actual fixed-image application uses ambient Killing pullback.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

/-- Under a negative definite invariant real form every solvable ideal is
central, by descent along its original terminating derived series.

Blueprint: unitary_shimura.compact_lie_central_radical
-/
theorem solvableIdeal_le_center_of_negative_invariant_form
    {U : Type*} [LieRing U] [LieAlgebra ℝ U]
    (B : LinearMap.BilinForm ℝ U) (hn : ∀ X ≠ 0, B X X < 0)
    (hinv : B.lieInvariant U) (I : LieIdeal ℝ U) [IsSolvable I] :
    I ≤ center ℝ U := by
  have hcyc (x y z : U) : B ⁅x, y⁆ z = B x ⁅y, z⁆ := by
    have h := hinv y x z
    rw [← lie_skew y x, map_neg, LinearMap.neg_apply] at h
    exact neg_injective h
  have hz (x : U) (hx : B x x = 0) : x = 0 := by
    by_contra hne
    exact (ne_of_lt (hn x hne)) hx
  have hstep (J : LieIdeal ℝ U) (hJ : ⁅J, J⁆ ≤ center ℝ U) : J ≤ center ℝ U := by
    have hab (x : U) (hx : x ∈ J) (y : U) (hy : y ∈ J) : ⁅x, y⁆ = 0 := by
      have hcentral : ⁅x, y⁆ ∈ center ℝ U := hJ (LieSubmodule.lie_mem_lie hx hy)
      have hc : ⁅y, ⁅x, y⁆⁆ = 0 := (mem_maxTrivSubmodule ℝ U U _).mp hcentral y
      apply hz
      rw [hcyc, hc, map_zero]
    intro x hx
    apply (mem_maxTrivSubmodule ℝ U U x).mpr
    intro y
    apply hz
    rw [hcyc, hab x hx ⁅y, x⁆ (J.lie_mem hx), map_zero]
  have hderived : ∀ n (J : LieIdeal ℝ U),
      derivedSeriesOfIdeal ℝ U n J = ⊥ → J ≤ center ℝ U := by
    intro n
    induction n with
    | zero =>
      intro J hJ
      change J = ⊥ at hJ
      rw [hJ]
      exact bot_le
    | succ n ih =>
      intro J hJ
      apply hstep J
      apply ih
      rw [derivedSeriesOfIdeal_add J n 1] at hJ
      simpa only [derivedSeriesOfIdeal_succ, derivedSeriesOfIdeal_zero] using hJ
  obtain ⟨n, hn⟩ := IsSolvable.solvable ℝ I
  exact hderived n I ((I.derivedSeries_eq_bot_iff n).mp hn)

/-- A finite-dimensional real Lie algebra with a negative definite
invariant form has its ordinary solvable radical equal to its center.

Blueprint: unitary_shimura.compact_lie_central_radical
-/
theorem hasCentralRadical_of_negative_invariant_form
    {U : Type*} [LieRing U] [LieAlgebra ℝ U] [FiniteDimensional ℝ U]
    (B : LinearMap.BilinForm ℝ U) (hn : ∀ X ≠ 0, B X X < 0)
    (hinv : B.lieInvariant U) : HasCentralRadical ℝ U :=
  hasCentralRadical_of_radical_le ℝ U
    (solvableIdeal_le_center_of_negative_invariant_form B hn hinv (radical ℝ U))

/-- The original compact algebra has central radical through its actual
injective fixed-image map into the ambient semisimple Cartan pair.

Blueprint: unitary_shimura.compact_lie_central_radical
-/
theorem hasCentralRadical_of_fixed_image
    {U L : Type*} [LieRing U] [LieAlgebra ℝ U] [FiniteDimensional ℝ U]
    [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [LieAlgebra.IsSemisimple ℝ L]
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : IsCartanInvolution θ)
    (d : U →ₗ⁅ℝ⁆ L) (hd : Function.Injective d) (hfix : ∀ X, θ (d X) = d X) :
    HasCentralRadical ℝ U := by
  let B : LinearMap.BilinForm ℝ U :=
    (killingForm ℝ L).compl₁₂ d.toLinearMap d.toLinearMap
  apply hasCentralRadical_of_negative_invariant_form B
  · intro x hx
    exact hθ.killingForm_neg ((mem_fixedLieSubalgebra θ (d x)).mpr (hfix x))
      (fun he ↦ hx (hd (he.trans d.map_zero.symm)))
  · intro x y z
    change killingForm ℝ L (d ⁅x, y⁆) (d z) = -killingForm ℝ L (d y) (d ⁅x, z⁆)
    rw [d.map_lie, d.map_lie]
    exact LieModule.traceForm_apply_lie_apply' ℝ L L _ _ _

end Langlands.RealCoveringGroups
