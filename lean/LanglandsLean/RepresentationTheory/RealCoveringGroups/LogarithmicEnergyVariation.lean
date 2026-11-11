import LanglandsLean.RepresentationTheory.RealCoveringGroups.RadialLieExponentialDifferential
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-! # First variation of the logarithmic energy -/

noncomputable section

open scoped ContDiff Manifold Topology

namespace Langlands.RealCoveringGroups

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G]

local notation "𝔤" => GroupLieAlgebra I G
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "IE" => 𝓘(ℝ, E)

set_option backward.isDefEq.respectTransparency false in
/-- The Lie exponential is a smooth local diffeomorphism at zero in the
underlying model space of the tangent Lie algebra.

Blueprint: unitary_shimura.logarithmic_energy_variation
-/
theorem exists_lieGroupExp_localDiffeomorph :
    ∃ Φ : PartialDiffeomorph IE I E G ∞, (0 : E) ∈ Φ.source ∧ Φ 0 = 1 ∧
      Set.EqOn (fun X : E ↦ lieGroupExp (I := I) (G := G) X) Φ Φ.source := by
  let e : E ≃L[ℝ] E := LieGroups.lieAlgebraModelEquiv (I := I) (G := G)
  obtain ⟨ψ, hzero, hone, hψ⟩ := LieGroups.exists_lieExp_localDiffeomorph_model (I := I) (G := G)
  let Φ := e.toDiffeomorph.toPartialDiffeomorph.trans ψ
  refine ⟨Φ, ?_, ?_, ?_⟩
  · change (0 : E) ∈ Set.univ ∩ e ⁻¹' ψ.source
    exact ⟨Set.mem_univ _, by simpa only [Set.mem_preimage, map_zero] using hzero⟩
  · change ψ (e 0) = 1
    rwa [map_zero]
  · intro X hX
    change X ∈ Set.univ ∩ e ⁻¹' ψ.source at hX
    change lieGroupExp (I := I) X = ψ (e X)
    have hx := hψ hX.2
    change LieGroups.lieExp (e.symm (e X)) = ψ (e X) at hx
    exact (lieGroupExp_eq_lieExp (I := I) (G := G) X).trans
      ((congrArg LieGroups.lieExp (e.symm_apply_apply X)).symm.trans hx)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- The first variation of a symmetric invariant quadratic energy is
twice the radial pairing with the left-translated exponential tangent.

Blueprint: unitary_shimura.logarithmic_energy_variation
-/
theorem hasDerivAt_logarithmic_energy
    (B : LinearMap.BilinForm ℝ 𝔤) (hs : B.IsSymm)
    (hB : ∀ g : G, ∀ X Y : 𝔤,
      B (LieGroups.lieAdjoint (I := I) g X) (LieGroups.lieAdjoint (I := I) g Y) = B X Y)
    (u : ℝ → E) (du : E) (hu : HasDerivAt u du 0) :
    HasDerivAt (fun t ↦ B (u t) (u t))
      (2 * B (u 0) (mfderiv IR I (fun t ↦ lieGroupExp (I := I) (-(u 0 : 𝔤)) *
        lieGroupExp (I := I) (G := G) (u t)) 0 (1 : ℝ))) 0 := by
  let X : E := u 0
  let a (t : ℝ) : E := X + t • du
  have ha : HasDerivAt a du 0 := by
    simpa only [a, id_eq, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const du).const_add X
  have ha0 : a 0 = X := by simp [a]
  let P (Z : E) := lieGroupExp (I := I) (-(X : 𝔤)) * lieGroupExp (I := I) (G := G) Z
  have hP : ContMDiff IE I ∞ P := contMDiff_const.mul contMDiff_lieGroupExp
  have hdiff : MDifferentiableAt IE I P X := hP.mdifferentiableAt (by simp)
  have hdu := mfderiv_comp_apply_of_eq (0 : ℝ) hdiff
    hu.hasFDerivAt.hasMFDerivAt.mdifferentiableAt (rfl : u 0 = X) (1 : ℝ)
  have hda := mfderiv_comp_apply_of_eq (0 : ℝ) hdiff
    ha.hasFDerivAt.hasMFDerivAt.mdifferentiableAt ha0 (1 : ℝ)
  have hdu' : mfderiv IR IE u 0 (1 : ℝ) = du := by
    rw [mfderiv_eq_fderiv]
    exact hu.deriv
  have hda' : mfderiv IR IE a 0 (1 : ℝ) = du := by
    rw [mfderiv_eq_fderiv]
    exact ha.deriv
  have hcomp : @Eq E (mfderiv IR I (P ∘ u) 0 (1 : ℝ))
      (mfderiv IR I (P ∘ a) 0 (1 : ℝ)) := by
    change @Eq E (mfderiv IR I (P ∘ u) 0 (1 : ℝ))
      (mfderiv IE I P X (mfderiv IR IE u 0 (1 : ℝ))) at hdu
    change @Eq E (mfderiv IR I (P ∘ a) 0 (1 : ℝ))
      (mfderiv IE I P X (mfderiv IR IE a 0 (1 : ℝ))) at hda
    rw [hdu'] at hdu
    rw [hda'] at hda
    exact hdu.trans hda.symm
  have hrad : B (u 0) (mfderiv IR I (P ∘ u) 0 (1 : ℝ)) = B (u 0) du :=
    (congrArg (fun v : E ↦ B (u 0) v) hcomp).trans
      (pairing_mfderiv_left_translate_lieGroupExp B hB (u 0) du)
  change HasDerivAt (fun t ↦ B (u t) (u t)) (2 * B (u 0) (mfderiv IR I (P ∘ u) 0 (1 : ℝ))) 0
  rw [hrad]
  let b : LinearMap.BilinForm ℝ E := B
  let C := b.toContinuousBilinearMap
  have hc := C.hasFDerivAt.comp_hasDerivAt 0 hu
  have henergy : HasDerivAt (fun t ↦ B (u t) (u t)) (B du (u 0) + B (u 0) du) 0 :=
    hc.clm_apply hu
  rwa [hs.eq du (u 0), ← two_mul] at henergy

set_option backward.isDefEq.respectTransparency false in
/-- The derivative of the quadratic energy of a local logarithm is
determined by the left-translated tangent of the group curve.

Blueprint: unitary_shimura.logarithmic_energy_variation
-/
theorem hasDerivAt_local_logarithmic_energy
    (B : LinearMap.BilinForm ℝ 𝔤) (hs : B.IsSymm)
    (hB : ∀ g : G, ∀ X Y : 𝔤,
      B (LieGroups.lieAdjoint (I := I) g X) (LieGroups.lieAdjoint (I := I) g Y) = B X Y)
    (Φ : PartialDiffeomorph IE I E G ∞)
    (hΦ : Set.EqOn (fun X : E ↦ lieGroupExp (I := I) (G := G) X) Φ Φ.source)
    (p : ℝ → G) (hp : MDifferentiableAt IR I p 0)
    (X : E) (hX : X ∈ Φ.source) (hp0 : p 0 = Φ X) :
    HasDerivAt (fun t ↦ B (Φ.symm (p t)) (Φ.symm (p t)))
      (2 * B X (mfderiv IR I (fun t ↦ (p 0)⁻¹ * p t) 0 (1 : ℝ))) 0 := by
  let u : ℝ → E := Φ.symm ∘ p
  have ht : p 0 ∈ Φ.target := hp0.symm ▸ Φ.map_source hX
  have hφd : MDifferentiableAt I IE Φ.symm (p 0) := Φ.symm.mdifferentiableAt (by simp) ht
  have hud : DifferentiableAt ℝ u 0 := (hφd.comp 0 hp).differentiableAt
  have hu0 : u 0 = X := by
    change Φ.symm (p 0) = X
    rw [hp0]
    exact Φ.left_inv hX
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), p t ∈ Φ.target :=
    hp.continuousAt (Φ.open_target.mem_nhds ht)
  have he : (fun t : ℝ ↦ lieGroupExp (I := I) (-(u 0 : 𝔤)) * lieGroupExp (I := I) (u t))
      =ᶠ[𝓝 0] (fun t : ℝ ↦ (p 0)⁻¹ * p t) := by
    filter_upwards [hnear] with t ht'
    have hu : u t ∈ Φ.source := Φ.map_target ht'
    have hx : lieGroupExp (I := I) (G := G) X = Φ X := hΦ hX
    have hut : lieGroupExp (I := I) (G := G) (u t) = Φ (u t) := hΦ hu
    rw [hu0, lieGroupExp_neg, hx, ← hp0, hut]
    exact congrArg ((p 0)⁻¹ * ·) (Φ.right_inv ht')
  have h := hasDerivAt_logarithmic_energy B hs hB u (deriv u 0) hud.hasDerivAt
  rw [he.mfderiv_eq, hu0] at h
  exact h

end Langlands.RealCoveringGroups
