import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupAdjointCubic
import LieGroups.ExponentialLocalChart

/-! # The local exponential and the centralizer of an exponential line -/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G]

/-- The two exponential constructions agree by uniqueness of the smooth
one-parameter subgroup with the given tangent.

Blueprint: unitary_shimura.maximal_compact_rotation_subgroup
-/
theorem lieGroupExp_eq_lieExp (X : GroupLieAlgebra I G) :
    lieGroupExp (I := I) X = LieGroups.lieExp X := by
  let γ (t : ℝ) := LieGroups.lieExp (t • X)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := LieGroups.lieExp_smul_contMDiff X
  have hzero : γ 0 = 1 := by simp [γ]
  have hadd (s t : ℝ) : γ (s + t) = γ s * γ t := LieGroups.lieExp_add_smul X s t
  have hd : mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) = X := by
    have h := congrArg (fun D : ℝ →L[ℝ] E ↦ D (1 : ℝ))
      (LieGroups.lieExp_smul_hasMFDerivAt_zero X).mfderiv
    change @Eq E (mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ)) ((1 : ℝ) • X) at h
    exact h.trans (one_smul ℝ X)
  have h := oneParameter_eq_lieGroupExp hγ hzero hadd 1
  rw [hd] at h
  calc
    lieGroupExp (I := I) X = lieGroupExp ((1 : ℝ) • X) := congrArg _ (one_smul ℝ X).symm
    _ = γ 1 := h.symm
    _ = LieGroups.lieExp X := congrArg (LieGroups.lieExp (I := I)) (one_smul ℝ X)

/-- The exponential restricts to a homeomorphism of open neighborhoods of
zero and the identity.

Blueprint: unitary_shimura.maximal_compact_rotation_subgroup
-/
theorem exists_lieGroupExp_localHomeomorph [FiniteDimensional ℝ E] :
    ∃ Φ : OpenPartialHomeomorph (GroupLieAlgebra I G) G,
      0 ∈ Φ.source ∧ Φ 0 = 1 ∧ Set.EqOn (lieGroupExp (I := I)) Φ Φ.source := by
  let e := LieGroups.lieAlgebraModelEquiv (I := I) (G := G)
  obtain ⟨ψ, hzero, hone, hψ⟩ := LieGroups.exists_lieExp_localHomeomorph_model (I := I) (G := G)
  let Φ := e.toHomeomorph.transOpenPartialHomeomorph ψ
  refine ⟨Φ, ?_, ?_, ?_⟩
  · change e 0 ∈ ψ.source
    rwa [map_zero]
  · change ψ (e 0) = 1
    rwa [map_zero]
  · intro X hX
    change e X ∈ ψ.source at hX
    have hx := hψ hX
    change LieGroups.lieExp (e.symm (e X)) = ψ (e X) at hx
    change lieGroupExp (I := I) X = ψ (e X)
    simpa only [e.symm_apply_apply, lieGroupExp_eq_lieExp] using hx

attribute [local instance] LieRing.ofAssociativeRing

local instance localExponentialMinSmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
/-- If an exponential line fixes a vector under the adjoint action, its
generator commutes with that vector.

Blueprint: unitary_shimura.maximal_compact_rotation_subgroup
-/
theorem lie_eq_zero_of_adjoint_exp_smul_fixed [FiniteDimensional ℝ E]
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (ρ : G →* Aˣ) (hρ : ContMDiff I 𝓘(ℝ, A) ∞ ρ) (hρi : Function.Injective ρ)
    (Z X : GroupLieAlgebra I G)
    (hfix : ∀ t : ℝ, LieGroups.lieAdjoint (I := I) (lieGroupExp (I := I) (t • Z)) X = X) :
    ⁅Z, X⁆ = 0 := by
  let d := (LieGroups.unitsLieAlgebraEquiv (A := A)).toLieHom.comp (LieGroups.homLieHom ρ hρ)
  let : Finite ρ.ker := by
    rw [ρ.ker_eq_bot_iff.mpr hρi]
    infer_instance
  have hdi : Function.Injective d := (LieGroups.unitsLieAlgebraEquiv (A := A)).injective.comp
    (injective_mfderiv_of_finite_ker ρ hρ)
  let Y := d Z
  let V := d X
  have he : (fun t : ℝ ↦ NormedSpace.exp (t • Y) * V * NormedSpace.exp (t • (-Y))) =
      fun _ : ℝ ↦ V := by
    funext t
    have h := (lieAdjoint_lieGroupExp_smul_eq_iff ρ hρ hρi Z X X t).mp (hfix t)
    change NormedSpace.exp (t • Y) * V * NormedSpace.exp ((-t) • Y) = V at h
    simpa only [smul_neg, neg_smul] using h
  have hd : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • Y) * V * NormedSpace.exp (t • (-Y)))
      (Y * V - V * Y) 0 := by
    have h := ((hasDerivAt_exp_smul_const Y (0 : ℝ)).mul_const V).mul
      (hasDerivAt_exp_smul_const (-Y) (0 : ℝ))
    change HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • Y) * V * NormedSpace.exp (t • (-Y))) _ 0 at h
    simpa only [zero_smul, NormedSpace.exp_zero, mul_one, one_mul, mul_neg, sub_eq_add_neg] using h
  rw [he] at hd
  have hb := hd.unique (hasDerivAt_const (0 : ℝ) V)
  apply hdi
  simpa only [d.map_lie, map_zero, Ring.lie_def] using hb

end Langlands.RealCoveringGroups
