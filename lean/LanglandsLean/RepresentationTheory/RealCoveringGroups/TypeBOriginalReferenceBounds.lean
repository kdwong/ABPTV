import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteLiftedPlanes
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBPositiveCoordinateReindex
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalProductRotationLevel

/-! The reference bounds in the original type B compact coordinates. -/

noncomputable section
open Matrix Module Representation RealCoveringGroup
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false
set_option Elab.async false
attribute [local instance] LieRing.ofAssociativeRing

section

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
end

section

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
end
open scoped SpecialOrthogonalCayley
variable {n : ℕ} {L R V B D A : Type*}
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D]
local notation "J₀" => Unit ⊕ Fin (n + 1)
local notation "Jₗ" => Fin (n + 2)
local notation "Jᵣ" => Fin (n + 1)
local notation "Uₗ" => (Fin 2 ⊕ Fin (Fintype.card Jₗ - 2)) ≃ Jₗ
local notation "Uᵣ" => (Fin 2 ⊕ Fin (Fintype.card Jᵣ - 2)) ≃ Jᵣ
local notation "Sₗ" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so Jₗ ℝ)
local notation "Sᵣ" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so Jᵣ ℝ)
local notation "Iₗ" => 𝓘(ℝ, ↥Sₗ)
local notation "Iᵣ" => 𝓘(ℝ, ↥Sᵣ)

variable
  (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Unit ⊕ Fin (n + 1)) ℝ) L)
  (hpL : IsCoveringMap
    (CL.proj : L → Matrix.specialOrthogonalGroup (Unit ⊕ Fin (n + 1)) ℝ))
  (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) R)
  (hpR : IsCoveringMap (CR.proj : R → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))

set_option backward.isDefEq.respectTransparency false in
/-- The original projected reference root rotations imply all plane bounds
required by the compact-product classification, after the proved coordinate
comparison. Only the original root-family spectral bounds are assumed. -/
theorem typeBOriginalProduct_plane_bounds_of_reference_root_curves
    (hV : Module.Finite ℂ V) (τ : Representation ℂ (L × R) V)
    (γ : A → ℝ → L × R) (hγ0 : ∀ a, γ a 0 = 1)
    (eL eS : (Fin 2 ⊕ B) ≃ J₀) (eR : (Fin 2 ⊕ D) ≃ Jᵣ)
    (hprojLong : ∀ (d : ℝ), d = 1 ∨ d = -1 → ∃ a,
      (∀ t, (CL.proj (γ a t).1, CR.proj (γ a t).2) =
        orthogonalPairedPlaneRotation eL eR d t) ∨
      (∀ t, (CL.proj (γ a t).1, CR.proj (γ a t).2) =
        orthogonalPairedPlaneRotation eL eR d (-t)))
    (hprojShort : ∃ a,
      (∀ t, (CL.proj (γ a t).1, CR.proj (γ a t).2) =
        orthogonalDoubledPlaneRotation (Q := Jᵣ) eS t) ∨
      (∀ t, (CL.proj (γ a t).1, CR.proj (γ a t).2) =
        orthogonalDoubledPlaneRotation (Q := Jᵣ) eS (-t))) (c : ℝ) :
    let CL' := typeBPositiveCoordinateCover CL
    let hpL' := typeBPositiveCoordinateCover_isCoveringMap CL hpL
    letI := typeACoveredCompactChartedSpace CL' hpL'
    letI := typeACoveredCompactLieGroup CL' hpL'
    letI := typeACoveredCompactChartedSpace CR hpR
    letI := typeACoveredCompactLieGroup CR hpR
    ∀ (hτ : IsSmoothFiniteRepresentation (I := (Iₗ).prod Iᵣ) hV τ)
      (hγ : ∀ a, ContMDiff 𝓘(ℝ, ℝ) ((Iₗ).prod Iᵣ) ∞ (γ a)),
      (∀ a z, (imaginaryFiniteRepresentationDifferential hV τ hτ
        (rootCompactGenerator (γ a) (hγ0 a))).HasEigenvalue z → ‖z‖ ≤ c) →
      ∃ fS : Uₗ,
        (∀ z, (imaginaryFiniteRepresentationDifferential hV τ hτ
          (rootCompactGenerator (I := (Iₗ).prod Iᵣ)
            (fun t : ℝ ↦ (typeACoveredCompactPlaneRotation CL' hpL' fS (2 * t), (1 : R)))
            (by simp))).HasEigenvalue z → ‖z‖ ≤ c) ∧
        (∀ (fL : Uₗ) (fR : Uᵣ) (d : ℝ), d = 1 ∨ d = -1 →
          let ζ : ℝ → L × R := fun t ↦
            (typeACoveredCompactPlaneRotation CL' hpL' fL t,
              typeACoveredCompactPlaneRotation CR hpR fR (d * t))
          let hζ : ζ 0 = 1 := by simp [ζ]
          ∀ z, (imaginaryFiniteRepresentationDifferential hV τ hτ
            (rootCompactGenerator ζ hζ)).HasEigenvalue z → ‖z‖ ≤ c) := by
  classical
  intro CL' hpL'
  letI := typeACoveredCompactChartedSpace CL' hpL'
  letI := typeACoveredCompactLieGroup CL' hpL'
  letI := typeACoveredCompactChartedSpace CR hpR
  letI := typeACoveredCompactLieGroup CR hpR
  intro hτ hγ hbound
  let e := typeBPositiveCoordinateEquiv n
  let F := specialOrthogonalReindex e
  obtain ⟨fL, hfL⟩ := exists_typeACompactPlaneRotation_fixed_complement (eL.trans e)
  obtain ⟨fS, hfS⟩ := exists_typeACompactPlaneRotation_fixed_complement (eS.trans e)
  obtain ⟨fR, hfR⟩ := exists_typeACompactPlaneRotation_fixed_complement eR
  have hlong : ∀ (d : ℝ), d = 1 ∨ d = -1 →
      ∃ (a : A) (s : ℝ), (s = 1 ∨ s = -1) ∧ ∀ t,
        (CL'.proj (γ a t).1, CR.proj (γ a t).2) =
          (typeACompactPlaneRotation fL (s * t),
            typeACompactPlaneRotation fR (d * (s * t))) := by
    intro d hd
    obtain ⟨a, he⟩ := hprojLong d hd
    have hsign : ∃ (s : ℝ), (s = 1 ∨ s = -1) ∧ ∀ t,
        (CL.proj (γ a t).1, CR.proj (γ a t).2) =
          (typeACompactPlaneRotation eL (s * t),
            typeACompactPlaneRotation eR (d * (s * t))) := by
      rcases he with he | he
      · exact ⟨1, Or.inl rfl, fun t ↦ by
          simpa only [one_mul, orthogonalPairedPlaneRotation] using he t⟩
      · exact ⟨-1, Or.inr rfl, fun t ↦ by
          simpa only [neg_one_mul, orthogonalPairedPlaneRotation] using he t⟩
    obtain ⟨s, hs, he⟩ := hsign
    refine ⟨a, s, hs, fun t ↦ ?_⟩
    have hh := congrArg (fun k : Matrix.specialOrthogonalGroup J₀ ℝ ×
      Matrix.specialOrthogonalGroup Jᵣ ℝ ↦ (F k.1, k.2)) (he t)
    change (F (CL.proj (γ a t).1), CR.proj (γ a t).2) = _
    simpa only [F, specialOrthogonalReindex_planeRotation, hfL, hfR] using hh
  have hshort : ∃ (a : A) (s : ℝ), (s = 1 ∨ s = -1) ∧ ∀ t,
      (CL'.proj (γ a t).1, CR.proj (γ a t).2) =
        (typeACompactPlaneRotation fS (2 * (s * t)), 1) := by
    obtain ⟨a, he⟩ := hprojShort
    have hsign : ∃ (s : ℝ), (s = 1 ∨ s = -1) ∧ ∀ t,
        (CL.proj (γ a t).1, CR.proj (γ a t).2) =
          (typeACompactPlaneRotation eS (2 * (s * t)), 1) := by
      rcases he with he | he
      · exact ⟨1, Or.inl rfl, fun t ↦ by
          simpa only [one_mul, orthogonalDoubledPlaneRotation] using he t⟩
      · exact ⟨-1, Or.inr rfl, fun t ↦ by
          simpa only [neg_one_mul, orthogonalDoubledPlaneRotation] using he t⟩
    obtain ⟨s, hs, he⟩ := hsign
    refine ⟨a, s, hs, fun t ↦ ?_⟩
    have hh := congrArg (fun k : Matrix.specialOrthogonalGroup J₀ ℝ ×
      Matrix.specialOrthogonalGroup Jᵣ ℝ ↦ (F k.1, k.2)) (he t)
    change (F (CL.proj (γ a t).1), CR.proj (γ a t).2) = _
    simpa only [F, specialOrthogonalReindex_planeRotation, hfS] using hh
  exact ⟨fS, typeBCoveredProduct_plane_bounds_of_projected_reference_curves
    CL' hpL' CR hpR hV τ γ hγ0 fL fS fR hlong hshort c hτ hγ hbound⟩

end Langlands.RealCoveringGroups
