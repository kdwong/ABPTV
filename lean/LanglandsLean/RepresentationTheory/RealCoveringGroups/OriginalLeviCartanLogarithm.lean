import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviGroupInvolution

/-! # The restricted Borel logarithm on the Levi Cartan -/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "Chart" E:arg => 𝓘(ℝ, E)

set_option backward.isDefEq.respectTransparency false in
/-- In a commuting square of Borel and ambient inclusions, the original
Cartan logarithm identity restricts to the Levi coordinates.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem mfderiv_restrictedBorelLog_eq_cartan
    {EB ED EG EJ A B D G J : Type*}
    [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [NormedAddCommGroup ED] [NormedSpace ℝ ED]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG]
    [NormedAddCommGroup EJ] [NormedSpace ℝ EJ]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [Group B] [TopologicalSpace B] [ChartedSpace EB B]
    [Group D] [TopologicalSpace D] [ChartedSpace ED D]
    [Group G] [TopologicalSpace G] [ChartedSpace EG G]
    [Group J] [TopologicalSpace J] [ChartedSpace EJ J]
    (i : B →* G) (q : D →* B) (k : D →* J) (j : J →* G)
    (hi : ContMDiff (Chart EB) (Chart EG) ∞ i)
    (hq : ContMDiff (Chart ED) (Chart EB) ∞ q)
    (hk : ContMDiff (Chart ED) (Chart EJ) ∞ k)
    (hj : ContMDiff (Chart EJ) (Chart EG) ∞ j)
    (hcomm : i.comp q = j.comp k)
    (a : Submodule ℝ EG) (b : Submodule ℝ EJ)
    (e : b ≃ₗ[ℝ] a) (c : a ≃ₗ[ℝ] A)
    (he : ∀ x : b, mfderiv (Chart EJ) (Chart EG) j 1 (x : EJ) = (e x : EG))
    (logA : B →* Multiplicative A)
    (hlog : ContMDiff (Chart EB) (Chart A) ∞ (fun x : B ↦ (logA x).toAdd))
    (hCartan : ∀ X : EB, ∀ hX : mfderiv (Chart EB) (Chart EG) i 1 X ∈ a,
      mfderiv (Chart EB) (Chart A) (fun x : B ↦ (logA x).toAdd) 1 X =
        c ⟨mfderiv (Chart EB) (Chart EG) i 1 X, hX⟩)
    (Y : ED) (hY : mfderiv (Chart ED) (Chart EJ) k 1 Y ∈ b) :
    mfderiv (Chart ED) (Chart A) (fun x : D ↦ ((logA.comp q) x).toAdd) 1 Y =
      c (e ⟨mfderiv (Chart ED) (Chart EJ) k 1 Y, hY⟩) := by
  let X := mfderiv (Chart ED) (Chart EB) q 1 Y
  let Z : b := ⟨mfderiv (Chart ED) (Chart EJ) k 1 Y, hY⟩
  have hleft := LieGroups.homLieDifferential_comp q i hq hi
  have hright := LieGroups.homLieDifferential_comp k j hk hj
  rw [hcomm, hright] at hleft
  have hX : mfderiv (Chart EB) (Chart EG) i 1 X = (e Z : EG) :=
    (DFunLike.congr_fun hleft Y).symm.trans (he Z)
  have hXa : mfderiv (Chart EB) (Chart EG) i 1 X ∈ a := hX.symm ▸ (e Z).property
  have hD := mfderiv_comp_apply_of_eq (x := (1 : D))
    (hlog.mdifferentiableAt (x := (1 : B)) (by simp))
    (hq.mdifferentiableAt (x := (1 : D)) (by simp)) q.map_one Y
  exact hD.trans ((hCartan X hXa).trans (congrArg c (Subtype.ext hX)))

end Langlands.RealCoveringGroups
