import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactPlaneSpectrum
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteLiftedPlanes
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationLevelRestriction

/-! Based covering comparisons and transfer of the actual paired long rotations. -/

noncomputable section

open Matrix Module Representation RealCoveringGroup
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false
set_option Elab.async false

attribute [local instance] LieRing.ofAssociativeRing

section BasedProduct

variable {BL BR L R : Type*} [Group BL] [Group BR] [Group L] [Group R]
  [TopologicalSpace BL] [TopologicalSpace BR] [TopologicalSpace L] [TopologicalSpace R]

/-- A continuous curve in a product of covers is determined by its two projected
curves and its identity initial value. -/
theorem coveredProduct_curve_eq_of_coordinate_projections
    (CL : AlgebraicDoubleCover BL L) (CR : AlgebraicDoubleCover BR R)
    (hpL : IsCoveringMap (CL.proj : L → BL))
    (hpR : IsCoveringMap (CR.proj : R → BR))
    (v : ℝ → L × R) (a : ℝ → L) (b : ℝ → R)
    (hv : Continuous v) (ha : Continuous a) (hb : Continuous b)
    (hv0 : v 0 = 1) (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (hleft : ∀ t, CL.proj (v t).1 = CL.proj (a t))
    (hright : ∀ t, CR.proj (v t).2 = CR.proj (b t)) :
    ∀ t, v t = (a t, b t) := by
  have heL : (CL.proj : L → BL) ∘ (fun t : ℝ ↦ (v t).1) = CL.proj ∘ a :=
    funext hleft
  have heR : (CR.proj : R → BR) ∘ (fun t : ℝ ↦ (v t).2) = CR.proj ∘ b :=
    funext hright
  have hL := hpL.eq_of_comp_eq hv.fst ha heL (0 : ℝ)
    ((congrArg Prod.fst hv0).trans ha0.symm)
  have hR := hpR.eq_of_comp_eq hv.snd hb heR (0 : ℝ)
    ((congrArg Prod.snd hv0).trans hb0.symm)
  intro t
  exact Prod.ext (congrFun hL t) (congrFun hR t)

end BasedProduct

section CoveredPlanes

variable {n : ℕ} {L : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]

local notation "Jₗ" => Fin (n + 1)
local notation "Uₗ" => (Fin 2 ⊕ Fin (Fintype.card Jₗ - 2)) ≃ Jₗ
local notation "Sₗ" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so Jₗ ℝ)
local notation "Iₗ" => 𝓘(ℝ, ↥Sₗ)

variable (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) L)
  (hpL : IsCoveringMap (CL.proj : L → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))

/-- The full based plane rotations in the compact cover are conjugate up to time reversal. -/
theorem exists_typeBCoveredCompactPlaneRotation_conjugate (e f : Uₗ) :
    ∃ (g : L) (u : ℝ), (u = 1 ∨ u = -1) ∧
      ∀ t, typeACoveredCompactPlaneRotation CL hpL f t =
        g * typeACoveredCompactPlaneRotation CL hpL e (u * t) * g⁻¹ := by
  obtain ⟨g0, u, hu, he⟩ := exists_typeACompactPlaneRotation_conjugate e f
  obtain ⟨g, hg⟩ := CL.surjective g0
  let α := typeACoveredCompactPlaneRotation CL hpL e
  let β := typeACoveredCompactPlaneRotation CL hpL f
  let ξ : ℝ → L := fun t ↦ g * α (u * t) * g⁻¹
  have hξ : Continuous ξ :=
    (continuous_const.mul (α.continuous.comp (continuous_const.mul continuous_id))).mul
      continuous_const
  have hproj : (CL.proj : L → Matrix.specialOrthogonalGroup Jₗ ℝ) ∘ β = CL.proj ∘ ξ := by
    funext t
    simp only [Function.comp_apply, ξ, α, β, map_mul, map_inv, hg]
    rw [typeACoveredCompactPlaneRotation_proj CL hpL f t,
      typeACoveredCompactPlaneRotation_proj CL hpL e (u * t)]
    exact he t
  have h0 : β 0 = ξ 0 := by
    simp only [β, ξ, α, mul_zero]
    rw [typeACoveredCompactPlaneRotation_zero CL hpL f,
      typeACoveredCompactPlaneRotation_zero CL hpL e]
    simp
  have hcurve := hpL.eq_of_comp_eq β.continuous hξ hproj (0 : ℝ) h0
  refine ⟨g, u, hu, fun t ↦ ?_⟩
  exact congrFun hcurve t

section ProductBounds

open scoped SpecialOrthogonalCayley

variable {ER HR R V : Type*}
  [NormedAddCommGroup ER] [NormedSpace ℝ ER] [TopologicalSpace HR]
  {IR : ModelWithCorners ℝ ER HR}
  [Group R] [TopologicalSpace R] [ChartedSpace HR R]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

set_option backward.isDefEq.respectTransparency false in
/-- Bounds for both relative orientations of a long rotation transfer between
arbitrary left planes. The right curve is retained. -/
theorem typeBCoveredProduct_long_plane_bound_transfer
    (hV : Module.Finite ℂ V) (τ : Representation ℂ (L × R) V)
    (e f : Uₗ) (η : ℝ → R)
    (hη : ContMDiff 𝓘(ℝ, ℝ) IR ∞ η) (hη0 : η 0 = 1) (c : ℝ) :
    letI := typeACoveredCompactChartedSpace CL hpL
    letI := typeACoveredCompactLieGroup CL hpL
    ∀ (hτ : IsSmoothFiniteRepresentation (I := (Iₗ).prod IR) hV τ),
      (∀ (d : ℝ), d = 1 ∨ d = -1 →
        let ξ : ℝ → L × R := fun t ↦ (typeACoveredCompactPlaneRotation CL hpL e t, η (d * t))
        let hξ : ξ 0 = 1 := Prod.ext (typeACoveredCompactPlaneRotation_zero CL hpL e)
          (by simp [ξ, hη0])
        ∀ z, (imaginaryFiniteRepresentationDifferential hV τ hτ
          (rootCompactGenerator ξ hξ)).HasEigenvalue z → ‖z‖ ≤ c) →
      ∀ (d : ℝ), d = 1 ∨ d = -1 →
        let ζ : ℝ → L × R := fun t ↦ (typeACoveredCompactPlaneRotation CL hpL f t, η (d * t))
        let hζ : ζ 0 = 1 := Prod.ext (typeACoveredCompactPlaneRotation_zero CL hpL f)
          (by simp [ζ, hη0])
        ∀ z, (imaginaryFiniteRepresentationDifferential hV τ hτ
          (rootCompactGenerator ζ hζ)).HasEigenvalue z → ‖z‖ ≤ c := by
  letI := typeACoveredCompactChartedSpace CL hpL
  letI := typeACoveredCompactLieGroup CL hpL
  intro hτ hlong d hd
  obtain ⟨g, u, hu, hconj⟩ := exists_typeBCoveredCompactPlaneRotation_conjugate CL hpL e f
  have hdu : d * u = 1 ∨ d * u = -1 := by
    rcases hd with rfl | rfl <;> rcases hu with rfl | rfl <;> norm_num
  let ξ : ℝ → L × R := fun t ↦ (typeACoveredCompactPlaneRotation CL hpL e t, η ((d * u) * t))
  let ζ : ℝ → L × R := fun t ↦ (typeACoveredCompactPlaneRotation CL hpL f t, η (d * t))
  have hξ0 : ξ 0 = 1 := Prod.ext (typeACoveredCompactPlaneRotation_zero CL hpL e)
    (by simp [ξ, hη0])
  have hζ0 : ζ 0 = 1 := Prod.ext (typeACoveredCompactPlaneRotation_zero CL hpL f)
    (by simp [ζ, hη0])
  have hscale (v : ℝ) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ ↦ v * t) :=
    contMDiff_const.mul contMDiff_id
  have hξ : ContMDiff 𝓘(ℝ, ℝ) ((Iₗ).prod IR) ∞ ξ :=
    (contMDiff_typeACoveredCompactPlaneRotation CL hpL e).prodMk (hη.comp (hscale (d * u)))
  have hζ : ContMDiff 𝓘(ℝ, ℝ) ((Iₗ).prod IR) ∞ ζ :=
    (contMDiff_typeACoveredCompactPlaneRotation CL hpL f).prodMk (hη.comp (hscale d))
  have heq (t : ℝ) : ζ t = (g, (1 : R)) * ξ (u * t) * (g, (1 : R))⁻¹ := by
    apply Prod.ext
    · change typeACoveredCompactPlaneRotation CL hpL f t =
        g * typeACoveredCompactPlaneRotation CL hpL e (u * t) * g⁻¹
      exact hconj t
    · change η (d * t) = (1 : R) * η ((d * u) * (u * t)) * (1 : R)⁻¹
      have htime : (d * u) * (u * t) = d * t := by
        rcases hu with rfl | rfl <;> ring
      simp only [one_mul, inv_one, mul_one, htime]
  exact rotationSpectralNormBound_of_conjugate_time_sign hV τ hτ ξ ζ hξ hζ hξ0 hζ0
    (g, (1 : R)) u hu heq c (hlong (d * u) hdu)

end ProductBounds
end CoveredPlanes

end Langlands.RealCoveringGroups
