import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalProductRotationLevel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactPlaneSpectrum

/-! # Levels under projection to the negative orthogonal factor -/

noncomputable section

open Matrix Module Representation
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley

variable {P Q U V : Type*} [Fintype P] [Fintype Q] [Fintype U] [Fintype V]
  [DecidableEq P] [DecidableEq Q] [DecidableEq U] [DecidableEq V]

local notation "SO[" J "]" => (Matrix.specialOrthogonalGroup J ℝ : Type _)
local notation "S₁" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so P ℝ)
local notation "S₂" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so Q ℝ)
local notation "I₂" => 𝓘(ℝ, ↥S₂)
local notation "I₁₂" => (ModelWithCorners.prod 𝓘(ℝ, ↥S₁) I₂)
local notation "K₁₂" => (SO[P] × SO[Q])
local notation "L₁₂" => GroupLieAlgebra I₁₂ K₁₂
local notation "p₂" => MonoidHom.snd SO[P] SO[Q]

/-- The tangent of the paired compact plane rotation.

Blueprint: unitary_shimura.orthogonal_negative_factor_level
-/
abbrev orthogonalPairedPlaneGenerator (e : Fin 2 ⊕ U ≃ P) (f : Fin 2 ⊕ V ≃ Q)
    (d : ℝ) : L₁₂ :=
  rootCompactGenerator (I := I₁₂) (orthogonalPairedPlaneRotation e f d)
    (orthogonalPairedPlaneRotation_zero e f d)

omit [Fintype V] [DecidableEq V] in
/-- The tangent of the doubled positive plane rotation.

Blueprint: unitary_shimura.orthogonal_negative_factor_level
-/
abbrev orthogonalDoubledPlaneGenerator (e : Fin 2 ⊕ U ≃ P) : L₁₂ :=
  rootCompactGenerator (I := I₁₂) (orthogonalDoubledPlaneRotation (Q := Q) e)
    (orthogonalDoubledPlaneRotation_zero e)

/-- A family consists of standard orthogonal compact generators if each
member is a paired or doubled plane tangent with either overall sign.

Blueprint: unitary_shimura.orthogonal_negative_factor_level
-/
def IsStandardOrthogonalGeneratorFamily {ι : Type*} (Z : ι → L₁₂) : Prop :=
  ∀ i,
    (∃ (e : Fin 2 ⊕ U ≃ P) (f : Fin 2 ⊕ V ≃ Q) (d : ℝ), (d = 1 ∨ d = -1) ∧
      (Z i = orthogonalPairedPlaneGenerator e f d ∨ Z i = -orthogonalPairedPlaneGenerator e f d)) ∨
    (∃ e : Fin 2 ⊕ U ≃ P,
      Z i = orthogonalDoubledPlaneGenerator e ∨ Z i = -orthogonalDoubledPlaneGenerator e)

set_option backward.isDefEq.respectTransparency false in
/-- A prescribed curve that is a standard paired or doubled rotation
up to parameter reversal has the corresponding tangent up to sign.

Blueprint: unitary_shimura.orthogonal_negative_factor_level
-/
theorem isStandardOrthogonalGeneratorFamily_of_curves {ι : Type*}
    (γ : ι → ℝ → K₁₂) (h₀ : ∀ i, γ i 0 = 1)
    (hγ : ∀ i,
      (∃ (e : Fin 2 ⊕ U ≃ P) (f : Fin 2 ⊕ V ≃ Q) (d : ℝ), (d = 1 ∨ d = -1) ∧
        ((∀ t, γ i t = orthogonalPairedPlaneRotation e f d t) ∨
          (∀ t, γ i t = orthogonalPairedPlaneRotation e f d (-t)))) ∨
      (∃ e : Fin 2 ⊕ U ≃ P,
        (∀ t, γ i t = orthogonalDoubledPlaneRotation (Q := Q) e t) ∨
          (∀ t, γ i t = orthogonalDoubledPlaneRotation (Q := Q) e (-t)))) :
    IsStandardOrthogonalGeneratorFamily (U := U) (V := V)
      (fun i ↦ rootCompactGenerator (I := I₁₂) (γ i) (h₀ i)) := by
  intro i
  have tangent (c : ℝ → K₁₂) (hc₀ : c 0 = 1) (hc : ContMDiff 𝓘(ℝ, ℝ) I₁₂ ∞ c)
      (h : (∀ t, γ i t = c t) ∨ ∀ t, γ i t = c (-t)) :
      rootCompactGenerator (I := I₁₂) (γ i) (h₀ i) = rootCompactGenerator (I := I₁₂) c hc₀ ∨
        rootCompactGenerator (I := I₁₂) (γ i) (h₀ i) =
          -rootCompactGenerator (I := I₁₂) c hc₀ := by
    rcases h with h | h
    · left
      simp only [rootCompactGenerator_eq_mfderiv, funext h]
    · right
      have hr := rootCompactGenerator_reverse c hc hc₀
      simp only [rootCompactGenerator_eq_mfderiv] at hr ⊢
      rw [show γ i = fun t ↦ c (-t) by exact funext h]
      exact hr
  rcases hγ i with ⟨e, f, d, hd, h⟩ | ⟨e, h⟩
  · exact Or.inl ⟨e, f, d, hd, tangent _ _ (contMDiff_orthogonalPairedPlaneRotation e f d) h⟩
  · exact Or.inr ⟨e, tangent _ _ (contMDiff_orthogonalDoubledPlaneRotation e) h⟩

variable {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X]

local notation "h₂" => (contMDiff_snd : ContMDiff I₁₂ I₂ ∞ p₂)

set_option backward.isDefEq.respectTransparency false in
/-- On a paired rotation, the negative-factor differential is the
differential of its coordinate-plane action with the corresponding sign.

Blueprint: unitary_shimura.orthogonal_negative_factor_level
-/
theorem orthogonalPairedPlaneRotation_negativeFactorDifferential
    (hX : Module.Finite ℂ X) (ρ : Representation ℂ SO[Q] X)
    (hs : IsSmoothFiniteRepresentation (I := I₂) hX ρ)
    (e : Fin 2 ⊕ U ≃ P) (f : Fin 2 ⊕ V ≃ Q) (d : ℝ) (hd : d = 1 ∨ d = -1) :
    imaginaryFiniteRepresentationDifferential hX (ρ.comp p₂) (hs.comp p₂ h₂)
      (orthogonalPairedPlaneGenerator e f d) =
    if d = 1 then imaginaryFiniteRepresentationDifferential hX ρ hs
      (rootCompactGenerator (typeACompactPlaneRotation f) (typeACompactPlaneRotation_zero f))
    else -imaginaryFiniteRepresentationDifferential hX ρ hs
      (rootCompactGenerator (typeACompactPlaneRotation f) (typeACompactPlaneRotation_zero f)) := by
  let γ := typeACompactPlaneRotation f
  have hγ := contMDiff_typeACompactPlaneRotation_cayley f
  have hγ₀ : γ 0 = 1 := typeACompactPlaneRotation_zero f
  rcases hd with rfl | rfl
  · rw [if_pos rfl]
    exact imaginaryFiniteRepresentationDifferential_comp_eq_of_curves
      hX ρ hs p₂ h₂ γ (orthogonalPairedPlaneRotation e f 1) hγ
      (contMDiff_orthogonalPairedPlaneRotation e f 1) hγ₀
      (orthogonalPairedPlaneRotation_zero e f 1)
      (fun t ↦ by change typeACompactPlaneRotation f (1 * t) = γ t; rw [one_mul])
  · rw [if_neg (by norm_num : (-1 : ℝ) ≠ 1)]
    let δ (t : ℝ) := γ (-t)
    have hδ : ContMDiff 𝓘(ℝ, ℝ) I₂ ∞ δ := hγ.comp contMDiff_id.neg
    have hδ₀ : δ 0 = 1 := by simpa only [δ, neg_zero] using hγ₀
    have h := imaginaryFiniteRepresentationDifferential_comp_eq_of_curves
      hX ρ hs p₂ h₂ δ (orthogonalPairedPlaneRotation e f (-1)) hδ
      (contMDiff_orthogonalPairedPlaneRotation e f (-1)) hδ₀
      (orthogonalPairedPlaneRotation_zero e f (-1))
      (fun t ↦ by change typeACompactPlaneRotation f (-1 * t) = δ t; rw [neg_one_mul])
    rw [show rootCompactGenerator δ hδ₀ = -rootCompactGenerator γ hγ₀ from
      rootCompactGenerator_reverse γ hγ hγ₀, imaginaryFiniteRepresentationDifferential_neg] at h
    exact h

set_option backward.isDefEq.respectTransparency false in
omit [Fintype V] [DecidableEq V] in
/-- The doubled short-root rotation has zero differential on a
representation pulled back from the negative compact factor.

Blueprint: unitary_shimura.orthogonal_negative_factor_level
-/
theorem orthogonalDoubledPlaneRotation_negativeFactorDifferential
    (hX : Module.Finite ℂ X) (ρ : Representation ℂ SO[Q] X)
    (hs : IsSmoothFiniteRepresentation (I := I₂) hX ρ) (e : Fin 2 ⊕ U ≃ P) :
    imaginaryFiniteRepresentationDifferential hX (ρ.comp p₂) (hs.comp p₂ h₂)
      (orthogonalDoubledPlaneGenerator e) = 0 := by
  have h := imaginaryFiniteRepresentationDifferential_comp_eq_of_curves
    hX ρ hs p₂ h₂ (fun _ ↦ 1) (orthogonalDoubledPlaneRotation (Q := Q) e)
    contMDiff_const (contMDiff_orthogonalDoubledPlaneRotation e) rfl
    (orthogonalDoubledPlaneRotation_zero e) (fun _ ↦ rfl)
  rw [h]
  have hzero : rootCompactGenerator (I := I₂) (fun _ ↦ (1 : SO[Q])) rfl = 0 := by
    rw [rootCompactGenerator_eq_mfderiv, mfderiv_const]
    rfl
  rw [hzero]
  simp [imaginaryFiniteRepresentationDifferential]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- Pullback from the negative compact factor preserves a plane level bound
on any family of standard orthogonal compact generators.

Blueprint: unitary_shimura.orthogonal_negative_factor_level
-/
theorem hasRepresentationLevelAtMost_orthogonalProduct_comp_snd
    {ι : Type*} (hX : Module.Finite ℂ X) (ρ : Representation ℂ SO[Q] X)
    (hs : IsSmoothFiniteRepresentation (I := I₂) hX ρ)
    (Z : ι → L₁₂) (hZ : IsStandardOrthogonalGeneratorFamily (U := U) (V := V) Z)
    (c : ℝ)
    (hl : HasRepresentationLevelAtMost hX ρ hs
      (fun f : Fin 2 ⊕ V ≃ Q ↦ rootCompactGenerator (typeACompactPlaneRotation f)
        (typeACompactPlaneRotation_zero f)) c) :
    HasRepresentationLevelAtMost hX (ρ.comp p₂) (hs.comp p₂ h₂) Z c := by
  let D := imaginaryFiniteRepresentationDifferential hX (ρ.comp p₂) (hs.comp p₂ h₂)
  refine ⟨hl.1, fun i z hz ↦ ?_⟩
  change (D (Z i)).HasEigenvalue z at hz
  have transfer (x : L₁₂) (he : Z i = x ∨ Z i = -x)
      (h : ∀ w, (D x).HasEigenvalue w → ‖w‖ ≤ c) : ‖z‖ ≤ c := by
    rcases he with he | he
    · exact h z (he ▸ hz)
    · rw [he, show D (-x) = -D x from imaginaryFiniteRepresentationDifferential_neg _ _ _ _] at hz
      simpa only [norm_neg] using h (-z) (Module.End.hasEigenvalue_neg_iff.mp hz)
  rcases hZ i with ⟨e, f, d, hd, he⟩ | ⟨e, he⟩
  · apply transfer (orthogonalPairedPlaneGenerator e f d) he
    intro w hw
    rw [show D _ = _ from orthogonalPairedPlaneRotation_negativeFactorDifferential hX ρ hs e f d hd]
      at hw
    split_ifs at hw with hd'
    · exact hl.2 f w hw
    · simpa only [norm_neg] using hl.2 f (-w) (Module.End.hasEigenvalue_neg_iff.mp hw)
  · apply transfer (orthogonalDoubledPlaneGenerator e) he
    intro w hw
    rw [show D _ = 0 from orthogonalDoubledPlaneRotation_negativeFactorDifferential hX ρ hs e] at hw
    obtain ⟨v, hv⟩ := hw.exists_hasEigenvector
    have hv' : w • v = 0 := hv.apply_eq_smul.symm
    have hzero : w = 0 := (smul_eq_zero.mp hv').resolve_right hv.2
    simpa only [hzero, norm_zero] using hl.1

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- A bound for the negative-factor pullback on one paired rotation gives
the same bound on every coordinate-plane rotation of the negative factor.

Blueprint: unitary_shimura.orthogonal_negative_factor_level
-/
theorem hasRepresentationLevelAtMost_negativeFactor_of_pairedRotation
    {β : Type*} [Fintype β] [DecidableEq β]
    (hX : Module.Finite ℂ X) (ρ : Representation ℂ SO[Q] X)
    (hs : IsSmoothFiniteRepresentation (I := I₂) hX ρ)
    (e : Fin 2 ⊕ U ≃ P) (f : Fin 2 ⊕ V ≃ Q) (d : ℝ) (hd : d = 1 ∨ d = -1)
    (c : ℝ) (hc : 0 ≤ c)
    (hl : ∀ z, (imaginaryFiniteRepresentationDifferential hX (ρ.comp p₂) (hs.comp p₂ h₂)
      (orthogonalPairedPlaneGenerator e f d)).HasEigenvalue z → ‖z‖ ≤ c) :
    HasRepresentationLevelAtMost hX ρ hs
      (fun f' : Fin 2 ⊕ β ≃ Q ↦ rootCompactGenerator (typeACompactPlaneRotation f')
        (typeACompactPlaneRotation_zero f')) c := by
  have hb : ∀ z, (imaginaryFiniteRepresentationDifferential hX ρ hs
      (rootCompactGenerator (typeACompactPlaneRotation f)
        (typeACompactPlaneRotation_zero f))).HasEigenvalue z → ‖z‖ ≤ c := by
    have h := hl
    rw [orthogonalPairedPlaneRotation_negativeFactorDifferential hX ρ hs e f d hd] at h
    split_ifs at h with h'
    · exact h
    · intro z hz
      simpa only [norm_neg] using h (-z) (Module.End.hasEigenvalue_neg_iff.mpr
        (by simpa only [neg_neg] using hz))
  refine ⟨hc, fun f' ↦ ?_⟩
  obtain ⟨g, u, hu, h⟩ := exists_typeACompactPlaneRotation_conjugate f f'
  exact rotationSpectralNormBound_of_conjugate_time_sign hX ρ hs
    (typeACompactPlaneRotation f) (typeACompactPlaneRotation f')
    (contMDiff_typeACompactPlaneRotation_cayley f) (contMDiff_typeACompactPlaneRotation_cayley f')
    (typeACompactPlaneRotation_zero f) (typeACompactPlaneRotation_zero f')
    g u hu h c hb

end Langlands.RealCoveringGroups
