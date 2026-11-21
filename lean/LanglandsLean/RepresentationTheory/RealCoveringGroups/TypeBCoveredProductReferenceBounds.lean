import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBCoveredPlaneConjugacy

/-! Spectral bounds deduced from the prescribed reference root curves. -/

noncomputable section

open Matrix Module Representation RealCoveringGroup
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false
set_option Elab.async false
attribute [local instance] LieRing.ofAssociativeRing

section ProjectedComparison

variable {BL BR L R EL HL ER HR V : Type*}
  [Group BL] [TopologicalSpace BL] [Group BR] [TopologicalSpace BR]
  [Group L] [TopologicalSpace L] [Group R] [TopologicalSpace R]
  [NormedAddCommGroup EL] [NormedSpace ℝ EL] [TopologicalSpace HL]
  [NormedAddCommGroup ER] [NormedSpace ℝ ER] [TopologicalSpace HR]
  {IL : ModelWithCorners ℝ EL HL} {IR : ModelWithCorners ℝ ER HR}
  [ChartedSpace HL L] [ChartedSpace HR R]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

set_option backward.isDefEq.respectTransparency false in
/-- Equality of the projected based curves, up to reversal of the parameter,
transfers a spectral bound to the actual curve in the covering product. -/
theorem coveredProduct_rotation_bound_of_projected_time_sign
    (CL : AlgebraicDoubleCover BL L) (CR : AlgebraicDoubleCover BR R)
    (hpL : IsCoveringMap (CL.proj : L → BL))
    (hpR : IsCoveringMap (CR.proj : R → BR))
    (hV : Module.Finite ℂ V) (τ : Representation ℂ (L × R) V)
    (hτ : IsSmoothFiniteRepresentation (I := IL.prod IR) hV τ)
    (γ η : ℝ → L × R)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (IL.prod IR) ∞ γ)
    (hη : ContMDiff 𝓘(ℝ, ℝ) (IL.prod IR) ∞ η)
    (hγ0 : γ 0 = 1) (hη0 : η 0 = 1)
    (s : ℝ) (hs : s = 1 ∨ s = -1)
    (he : ∀ t, (CL.proj (γ t).1, CR.proj (γ t).2) =
      (CL.proj (η (s * t)).1, CR.proj (η (s * t)).2))
    (c : ℝ)
    (hbound : ∀ z, (imaginaryFiniteRepresentationDifferential hV τ hτ
      (rootCompactGenerator γ hγ0)).HasEigenvalue z → ‖z‖ ≤ c) :
    ∀ z, (imaginaryFiniteRepresentationDifferential hV τ hτ
      (rootCompactGenerator η hη0)).HasEigenvalue z → ‖z‖ ≤ c := by
  have hscale : Continuous (fun t : ℝ ↦ s * t) := continuous_const.mul continuous_id
  have hcurve (t : ℝ) : γ t = η (s * t) :=
    coveredProduct_curve_eq_of_coordinate_projections CL CR hpL hpR γ
      (fun t ↦ (η (s * t)).1) (fun t ↦ (η (s * t)).2)
      hγ.continuous (hη.continuous.fst.comp hscale) (hη.continuous.snd.comp hscale)
      hγ0 (by simp [hη0]) (by simp [hη0])
      (fun t ↦ congrArg Prod.fst (he t)) (fun t ↦ congrArg Prod.snd (he t)) t
  have heq (t : ℝ) : η t = (1 : L × R) * γ (s * t) * (1 : L × R)⁻¹ := by
    have htime : s * (s * t) = t := by
      rcases hs with rfl | rfl <;> ring
    simpa only [one_mul, inv_one, mul_one, htime] using (hcurve (s * t)).symm
  exact rotationSpectralNormBound_of_conjugate_time_sign hV τ hτ γ η hγ hη hγ0 hη0
    1 s hs heq c hbound

end ProjectedComparison

section RightPlanes

open scoped SpecialOrthogonalCayley

variable {n : ℕ} {L R EL HL V : Type*}
  [Group L] [TopologicalSpace L]
  [NormedAddCommGroup EL] [NormedSpace ℝ EL] [TopologicalSpace HL]
  {IL : ModelWithCorners ℝ EL HL} [ChartedSpace HL L]
  [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

local notation "Jᵣ" => Fin (n + 1)
local notation "Uᵣ" => (Fin 2 ⊕ Fin (Fintype.card Jᵣ - 2)) ≃ Jᵣ
local notation "Sᵣ" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so Jᵣ ℝ)
local notation "Iᵣ" => 𝓘(ℝ, ↥Sᵣ)

set_option backward.isDefEq.respectTransparency false in
/-- Both relative orientations suffice to transfer a paired rotation bound
between any two right planes, while retaining the left curve. -/
theorem typeBCoveredProduct_right_plane_bound_transfer
    (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) R)
    (hpR : IsCoveringMap (CR.proj : R → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))
    (hV : Module.Finite ℂ V) (τ : Representation ℂ (L × R) V)
    (e f : Uᵣ) (γ : ℝ → L)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) IL ∞ γ) (hγ0 : γ 0 = 1) (c : ℝ) :
    letI := typeACoveredCompactChartedSpace CR hpR
    letI := typeACoveredCompactLieGroup CR hpR
    ∀ (hτ : IsSmoothFiniteRepresentation (I := IL.prod Iᵣ) hV τ),
      (∀ (d : ℝ), d = 1 ∨ d = -1 →
        let ξ : ℝ → L × R := fun t ↦
          (γ t, typeACoveredCompactPlaneRotation CR hpR e (d * t))
        let hξ : ξ 0 = 1 := Prod.ext hγ0 (by simp [ξ])
        ∀ z, (imaginaryFiniteRepresentationDifferential hV τ hτ
          (rootCompactGenerator ξ hξ)).HasEigenvalue z → ‖z‖ ≤ c) →
      ∀ (d : ℝ), d = 1 ∨ d = -1 →
        let ζ : ℝ → L × R := fun t ↦
          (γ t, typeACoveredCompactPlaneRotation CR hpR f (d * t))
        let hζ : ζ 0 = 1 := Prod.ext hγ0 (by simp [ζ])
        ∀ z, (imaginaryFiniteRepresentationDifferential hV τ hτ
          (rootCompactGenerator ζ hζ)).HasEigenvalue z → ‖z‖ ≤ c := by
  letI := typeACoveredCompactChartedSpace CR hpR
  letI := typeACoveredCompactLieGroup CR hpR
  intro hτ hlong d hd
  obtain ⟨g, u, hu, hconj⟩ := exists_typeBCoveredCompactPlaneRotation_conjugate CR hpR e f
  have hud : u * d = 1 ∨ u * d = -1 := by
    rcases hu with rfl | rfl <;> rcases hd with rfl | rfl <;> norm_num
  let ξ : ℝ → L × R := fun t ↦
    (γ t, typeACoveredCompactPlaneRotation CR hpR e ((u * d) * t))
  let ζ : ℝ → L × R := fun t ↦
    (γ t, typeACoveredCompactPlaneRotation CR hpR f (d * t))
  have hξ0 : ξ 0 = 1 := Prod.ext hγ0 (by simp [ξ])
  have hζ0 : ζ 0 = 1 := Prod.ext hγ0 (by simp [ζ])
  have hscale (v : ℝ) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ ↦ v * t) :=
    contMDiff_const.mul contMDiff_id
  have hξ : ContMDiff 𝓘(ℝ, ℝ) (IL.prod Iᵣ) ∞ ξ :=
    hγ.prodMk ((contMDiff_typeACoveredCompactPlaneRotation CR hpR e).comp (hscale (u * d)))
  have hζ : ContMDiff 𝓘(ℝ, ℝ) (IL.prod Iᵣ) ∞ ζ :=
    hγ.prodMk ((contMDiff_typeACoveredCompactPlaneRotation CR hpR f).comp (hscale d))
  have heq (t : ℝ) : ζ t = ((1 : L), g) * ξ ((1 : ℝ) * t) * ((1 : L), g)⁻¹ := by
    apply Prod.ext
    · simp [ξ, ζ]
    · change typeACoveredCompactPlaneRotation CR hpR f (d * t) =
        g * typeACoveredCompactPlaneRotation CR hpR e ((u * d) * (1 * t)) * g⁻¹
      simpa only [one_mul, mul_assoc] using hconj (d * t)
  exact rotationSpectralNormBound_of_conjugate_time_sign hV τ hτ ξ ζ hξ hζ hξ0 hζ0
    ((1 : L), g) 1 (Or.inl rfl) heq c (hlong (u * d) hud)

end RightPlanes

section BothPlanes

open scoped SpecialOrthogonalCayley

variable {m n : ℕ} {L R V : Type*}
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

local notation "Jₗ" => Fin (m + 1)
local notation "Jᵣ" => Fin (n + 1)
local notation "Uₗ" => (Fin 2 ⊕ Fin (Fintype.card Jₗ - 2)) ≃ Jₗ
local notation "Uᵣ" => (Fin 2 ⊕ Fin (Fintype.card Jᵣ - 2)) ≃ Jᵣ
local notation "Sₗ" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so Jₗ ℝ)
local notation "Sᵣ" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so Jᵣ ℝ)
local notation "Iₗ" => 𝓘(ℝ, ↥Sₗ)
local notation "Iᵣ" => 𝓘(ℝ, ↥Sᵣ)

variable
  (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (m + 1)) ℝ) L)
  (hpL : IsCoveringMap (CL.proj : L → Matrix.specialOrthogonalGroup (Fin (m + 1)) ℝ))
  (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) R)
  (hpR : IsCoveringMap (CR.proj : R → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))

set_option backward.isDefEq.respectTransparency false in
/-- Bounds on both orientations for one pair of planes imply the same
bounds for every ordered pair of planes in the covering product. -/
theorem typeBCoveredProduct_all_long_plane_bounds
    (hV : Module.Finite ℂ V) (τ : Representation ℂ (L × R) V)
    (eL : Uₗ) (eR : Uᵣ) (c : ℝ) :
    letI := typeACoveredCompactChartedSpace CL hpL
    letI := typeACoveredCompactLieGroup CL hpL
    letI := typeACoveredCompactChartedSpace CR hpR
    letI := typeACoveredCompactLieGroup CR hpR
    ∀ (hτ : IsSmoothFiniteRepresentation (I := (Iₗ).prod Iᵣ) hV τ),
      (∀ (d : ℝ), d = 1 ∨ d = -1 →
        let ξ : ℝ → L × R := fun t ↦
          (typeACoveredCompactPlaneRotation CL hpL eL t,
            typeACoveredCompactPlaneRotation CR hpR eR (d * t))
        let hξ : ξ 0 = 1 := by simp [ξ]
        ∀ z, (imaginaryFiniteRepresentationDifferential hV τ hτ
          (rootCompactGenerator ξ hξ)).HasEigenvalue z → ‖z‖ ≤ c) →
      ∀ (fL : Uₗ) (fR : Uᵣ) (d : ℝ), d = 1 ∨ d = -1 →
        let ζ : ℝ → L × R := fun t ↦
          (typeACoveredCompactPlaneRotation CL hpL fL t,
            typeACoveredCompactPlaneRotation CR hpR fR (d * t))
        let hζ : ζ 0 = 1 := by simp [ζ]
        ∀ z, (imaginaryFiniteRepresentationDifferential hV τ hτ
          (rootCompactGenerator ζ hζ)).HasEigenvalue z → ‖z‖ ≤ c := by
  letI := typeACoveredCompactChartedSpace CL hpL
  letI := typeACoveredCompactLieGroup CL hpL
  letI := typeACoveredCompactChartedSpace CR hpR
  letI := typeACoveredCompactLieGroup CR hpR
  intro hτ hlong fL fR
  have hleft := typeBCoveredProduct_long_plane_bound_transfer CL hpL hV τ eL fL
    (typeACoveredCompactPlaneRotation CR hpR eR)
    (contMDiff_typeACoveredCompactPlaneRotation CR hpR eR)
    (typeACoveredCompactPlaneRotation_zero CR hpR eR) c hτ hlong
  exact typeBCoveredProduct_right_plane_bound_transfer CR hpR hV τ eR fR
    (typeACoveredCompactPlaneRotation CL hpL fL)
    (contMDiff_typeACoveredCompactPlaneRotation CL hpL fL)
    (typeACoveredCompactPlaneRotation_zero CL hpL fL) c hτ hleft

set_option backward.isDefEq.respectTransparency false in
/-- The projected reference root curves imply the doubled short-plane bound
and every paired long-plane bound, without assuming bounds on additional roots. -/
theorem typeBCoveredProduct_plane_bounds_of_projected_reference_curves
    {A : Type*} (hV : Module.Finite ℂ V) (τ : Representation ℂ (L × R) V)
    (γ : A → ℝ → L × R) (hγ0 : ∀ a, γ a 0 = 1)
    (eL eS : Uₗ) (eR : Uᵣ)
    (hprojLong : ∀ (d : ℝ), d = 1 ∨ d = -1 →
      ∃ (a : A) (s : ℝ), (s = 1 ∨ s = -1) ∧ ∀ t,
        (CL.proj (γ a t).1, CR.proj (γ a t).2) =
          (typeACompactPlaneRotation eL (s * t), typeACompactPlaneRotation eR (d * (s * t))))
    (hprojShort : ∃ (a : A) (s : ℝ), (s = 1 ∨ s = -1) ∧ ∀ t,
      (CL.proj (γ a t).1, CR.proj (γ a t).2) =
        (typeACompactPlaneRotation eS (2 * (s * t)), 1)) (c : ℝ) :
    letI := typeACoveredCompactChartedSpace CL hpL
    letI := typeACoveredCompactLieGroup CL hpL
    letI := typeACoveredCompactChartedSpace CR hpR
    letI := typeACoveredCompactLieGroup CR hpR
    ∀ (hτ : IsSmoothFiniteRepresentation (I := (Iₗ).prod Iᵣ) hV τ)
      (hγ : ∀ a, ContMDiff 𝓘(ℝ, ℝ) ((Iₗ).prod Iᵣ) ∞ (γ a)),
      (∀ a z, (imaginaryFiniteRepresentationDifferential hV τ hτ
        (rootCompactGenerator (γ a) (hγ0 a))).HasEigenvalue z → ‖z‖ ≤ c) →
      (∀ z, (imaginaryFiniteRepresentationDifferential hV τ hτ
        (rootCompactGenerator (I := (Iₗ).prod Iᵣ)
          (fun t : ℝ ↦ (typeACoveredCompactPlaneRotation CL hpL eS (2 * t), (1 : R)))
          (by simp))).HasEigenvalue z → ‖z‖ ≤ c) ∧
      (∀ (fL : Uₗ) (fR : Uᵣ) (d : ℝ), d = 1 ∨ d = -1 →
        let ζ : ℝ → L × R := fun t ↦
          (typeACoveredCompactPlaneRotation CL hpL fL t,
            typeACoveredCompactPlaneRotation CR hpR fR (d * t))
        let hζ : ζ 0 = 1 := by simp [ζ]
        ∀ z, (imaginaryFiniteRepresentationDifferential hV τ hτ
          (rootCompactGenerator ζ hζ)).HasEigenvalue z → ‖z‖ ≤ c) := by
  letI := typeACoveredCompactChartedSpace CL hpL
  letI := typeACoveredCompactLieGroup CL hpL
  letI := typeACoveredCompactChartedSpace CR hpR
  letI := typeACoveredCompactLieGroup CR hpR
  intro hτ hγ hbound
  have hscale (v : ℝ) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun t : ℝ ↦ v * t) :=
    contMDiff_const.mul contMDiff_id
  constructor
  · obtain ⟨a, s, hs, he⟩ := hprojShort
    let η : ℝ → L × R := fun t ↦
      (typeACoveredCompactPlaneRotation CL hpL eS (2 * t), (1 : R))
    have hη0 : η 0 = 1 := by simp [η]
    have hη : ContMDiff 𝓘(ℝ, ℝ) ((Iₗ).prod Iᵣ) ∞ η :=
      ((contMDiff_typeACoveredCompactPlaneRotation CL hpL eS).comp (hscale 2)).prodMk
        contMDiff_const
    apply coveredProduct_rotation_bound_of_projected_time_sign CL CR hpL hpR hV τ hτ
      (γ a) η (hγ a) hη (hγ0 a) hη0 s hs ?_ c (hbound a)
    intro t
    simpa only [η, typeACoveredCompactPlaneRotation_proj, map_one] using he t
  · apply typeBCoveredProduct_all_long_plane_bounds CL hpL CR hpR hV τ eL eR c hτ
    intro d hd
    obtain ⟨a, s, hs, he⟩ := hprojLong d hd
    let η : ℝ → L × R := fun t ↦
      (typeACoveredCompactPlaneRotation CL hpL eL t,
        typeACoveredCompactPlaneRotation CR hpR eR (d * t))
    have hη0 : η 0 = 1 := by simp [η]
    have hη : ContMDiff 𝓘(ℝ, ℝ) ((Iₗ).prod Iᵣ) ∞ η :=
      (contMDiff_typeACoveredCompactPlaneRotation CL hpL eL).prodMk
        ((contMDiff_typeACoveredCompactPlaneRotation CR hpR eR).comp (hscale d))
    apply coveredProduct_rotation_bound_of_projected_time_sign CL CR hpL hpR hV τ hτ
      (γ a) η (hγ a) hη (hγ0 a) hη0 s hs ?_ c (hbound a)
    intro t
    simpa only [η, typeACoveredCompactPlaneRotation_proj] using he t

end BothPlanes

end Langlands.RealCoveringGroups
