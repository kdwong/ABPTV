import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpinCoordinateRotation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationLevelRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothFiniteRepresentationUnits

/-! # The compact action associated with an even Clifford representation -/

noncomputable section

open Langlands.ClassicalAndExceptionalGroups CliffordAlgebra Matrix Module RealCoveringGroup Representation
open scoped ContDiff Manifold Matrix.Norms.Operator Langlands.RealCoveringGroups.SpecialOrthogonalCayley

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

set_option Elab.async false
set_option autoImplicit false

variable {n : ℕ} {L V : Type*} [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [T2Space L]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]

local notation "J" => Fin (n + 1)
local notation "U" => (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J
local notation "SO" => Matrix.specialOrthogonalGroup J ℝ
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iₒ" => 𝓘(ℝ, ↥S)
local notation "b" => Pi.basisFun ℝ J
private local instance : IsUniformAddGroup ↥S := (S).toAddSubgroup.isUniformAddGroup
private local instance : CompleteSpace ↥S := FiniteDimensional.complete ℝ ↥S
private local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)

variable (s : ℝ)
local notation "Q" => QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ s)
local notation "Cl" => CliffordAlgebra Q
local notation "Cl₀" => CliffordAlgebra.even Q
local notation "u" => fun j : J ↦ CliffordAlgebra.ι Q (b j)

variable
  [TopologicalSpace (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ s)))]
  [IsModuleTopology ℝ (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ s)))]
  (C : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) L)
  (hp : IsCoveringMap (C.proj : L → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))
  (E : L ≃ₜ* spinGroup (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ s)))
  (ρ : CliffordAlgebra.even (QuadraticMap.weightedSumSquares ℝ
    (fun _ : Fin (n + 1) ↦ s)) →ₐ[ℝ] Module.End ℂ V)

local notation "γ" => typeACoveredCompactPlaneRotation C hp
local notation "h₀" => typeACoveredCompactPlaneRotation_zero C hp
local notation "Z" => fun e : U ↦ rootCompactGenerator (I := Iₒ) (γ e) (h₀ e)

include s E ρ in
/-- The pullback of an even Clifford action to the covered compact factor. -/
def evenCliffordCompactRepresentation : Representation ℂ L V :=
  ρ.toMonoidHom.comp (evenCliffordSpinInclusion.comp E.toMulEquiv.toMonoidHom)

local notation "σ" => evenCliffordCompactRepresentation s E ρ

include s C hp E ρ in
set_option backward.isDefEq.respectTransparency false in
/-- The even Clifford action gives a smooth compact representation in the
pulled-back orthogonal atlas. -/
theorem isSmoothFiniteRepresentation_evenCliffordCompact :
    letI := typeACoveredCompactChartedSpace C hp
    letI := typeACoveredCompactLieGroup C hp
    IsSmoothFiniteRepresentation (I := Iₒ) inferInstance σ := by
  letI := typeACoveredCompactChartedSpace C hp
  letI := typeACoveredCompactLieGroup C hp
  let F := Fin (finrank ℂ V) → ℂ
  let e : V ≃ₗ[ℂ] F := (Module.finBasis ℂ V).equivFun
  let A := F →L[ℂ] F
  let M : (Module.End ℂ V) ≃ₐ[ℂ] A :=
    (e.conjAlgEquiv ℂ).trans (Module.End.toContinuousLinearMap F)
  let R := (Units.map M.toMonoidHom).comp (σ).asGroupHom
  obtain ⟨P, hP⟩ := (Cl₀).val.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  let Φ : Cl →ₗ[ℝ] A := (M.toLinearMap.restrictScalars ℝ).comp (ρ.toLinearMap.comp P)
  have hΦ : Continuous Φ := IsModuleTopology.continuous_of_linearMap Φ
  have hR₁ : Continuous (fun g : L ↦ (R g : A)) := by
    have h := hΦ.comp (continuous_subtype_val.comp E.continuous)
    refine h.congr fun g ↦ ?_
    change M (ρ (P ((E g : spinGroup Q) : Cl))) = M (ρ (evenCliffordSpinInclusion (E g)))
    exact congrArg (M ∘ ρ) (LinearMap.congr_fun hP (evenCliffordSpinInclusion (E g)))
  have hR : Continuous R := Units.continuous_iff.mpr ⟨hR₁, by
    change Continuous (fun g : L ↦ ((R g)⁻¹ : Aˣ).val)
    have hi : (fun g : L ↦ ((R g)⁻¹ : Aˣ).val) = fun g : L ↦ (R g⁻¹).val := by
      funext g
      rw [map_inv]
    rw [hi]
    exact hR₁.comp continuous_inv⟩
  have hs : ContMDiff Iₒ 𝓘(ℝ, A) ∞ R := TauCeti.Lie.contMDiff_of_continuous_monoidHom R hR
  obtain ⟨τ, hτ, hact, -⟩ := exists_smoothFiniteRepresentation_of_units inferInstance e R hs
  have h : τ = σ := by
    ext g v
    apply e.injective
    calc
      e (τ g v) = (R g : A) (e v) := hact g v
      _ = e (σ g v) := by
        change e (σ g (e.symm (e v))) = e (σ g v)
        rw [e.symm_apply_apply]
  exact h ▸ hτ

include s in
private def spinPlaneCliffordBivector (e : U) : Cl₀ :=
  s • ⟨u (e (.inl 0)) * u (e (.inl 1)),
    CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero Q _ _⟩

include s in
private theorem spinPlaneCliffordBivector_sq (hs : s = 1 ∨ s = -1) (e : U) :
    spinPlaneCliffordBivector s e * spinPlaneCliffordBivector s e = -1 := by
  let i := e (.inl 0)
  let j := e (.inl 1)
  have hij : i ≠ j := fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (Sum.inl.inj (e.injective h))
  have hss : s * s = 1 := by rcases hs with h | h <;> norm_num [h]
  have hcomm := CliffordAlgebra.ι_mul_ι_comm_of_isOrtho (typeDCliffordCoordinate_ortho s j i hij.symm)
  change u j * u i = -(u i * u j) at hcomm
  have hii : u i * u i = s • (1 : Cl) := by
    rw [CliffordAlgebra.ι_sq_scalar, typeDCliffordCoordinate_sq, Algebra.algebraMap_eq_smul_one]
  have hjj : u j * u j = s • (1 : Cl) := by
    rw [CliffordAlgebra.ι_sq_scalar, typeDCliffordCoordinate_sq, Algebra.algebraMap_eq_smul_one]
  apply Subtype.ext
  change (s • (u i * u j)) * (s • (u i * u j)) = -1
  rw [smul_mul_smul_comm, hss, one_smul]
  calc
    (u i * u j) * (u i * u j) = u i * (u j * u i) * u j := by
      simp only [mul_assoc]
    _ = -((u i * u i) * (u j * u j)) := by
      rw [hcomm]
      simp only [mul_neg, neg_mul, mul_assoc]
    _ = -1 := by
      rw [hii, hjj, smul_mul_smul_comm, hss, one_smul, one_mul]

variable (hs : s = 1 ∨ s = -1)
  (hE : ∀ g, (C.proj g).val = LinearMap.toMatrixAlgEquiv'
    (spinVectorAction (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ s))
      (E g) : Module.End ℝ (Fin (n + 1) → ℝ)))

include s C hp E ρ hs hE in
/-- The represented coordinate rotation is the half-angle cosine plus
the half-angle sine times the represented unit bivector. -/
theorem evenCliffordCompact_rotation (e : U) (t : ℝ) :
    σ (γ e t) = Real.cos (t / 2) • (1 : Module.End ℂ V) +
      Real.sin (t / 2) • σ (γ e Real.pi) := by
  let B := spinPlaneCliffordBivector s e
  have h (x : ℝ) : evenCliffordSpinInclusion (E (γ e x)) =
      Real.cos (x / 2) • (1 : Cl₀) + Real.sin (x / 2) • B :=
    Subtype.ext (typeACoveredCompact_rotation_clifford s hs C hp E hE e x)
  have he : σ (γ e Real.pi) = ρ B := by
    change ρ (evenCliffordSpinInclusion (E (γ e Real.pi))) = ρ B
    rw [h]
    simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  change ρ (evenCliffordSpinInclusion (E (γ e t))) = _
  rw [h, map_add, map_smul, map_smul, map_one, he]

include s C hp E ρ hs hE in
set_option backward.isDefEq.respectTransparency false in
/-- Each normalized plane differential in an even Clifford action has
eigenvalues of norm at most one-half. -/
theorem hasRepresentationLevelAtMost_evenCliffordCompact
    : letI := typeACoveredCompactChartedSpace C hp
      letI := typeACoveredCompactLieGroup C hp
      ∀ hσ : IsSmoothFiniteRepresentation (I := Iₒ) inferInstance σ,
        HasRepresentationLevelAtMost inferInstance σ hσ Z (1 / 2) := by
  letI := typeACoveredCompactChartedSpace C hp
  letI := typeACoveredCompactLieGroup C hp
  intro hσ
  refine ⟨by norm_num, fun e z hz ↦ ?_⟩
  let B := σ (γ e Real.pi)
  have hB : B * B = -1 := by
    change σ (γ e Real.pi) * σ (γ e Real.pi) = -1
    have he : evenCliffordSpinInclusion (E (γ e Real.pi)) = spinPlaneCliffordBivector s e := by
      apply Subtype.ext
      change (E (γ e Real.pi) : Cl) = (spinPlaneCliffordBivector s e : Cl)
      simpa [spinPlaneCliffordBivector, Real.cos_pi_div_two, Real.sin_pi_div_two] using
        typeACoveredCompact_rotation_clifford s hs C hp E hE e Real.pi
    change ρ (evenCliffordSpinInclusion (E (γ e Real.pi))) *
      ρ (evenCliffordSpinInclusion (E (γ e Real.pi))) = -1
    rw [he, ← map_mul, spinPlaneCliffordBivector_sq s hs, map_neg, map_one]
  let f := (Module.finBasis ℂ V).equivFun
  have hfr (a : ℝ) (x : V) : f (a • x) = a • f x :=
    (f.restrictScalars ℝ).map_smul a x
  have hd (x : V) : finiteRepresentationDifferential inferInstance σ hσ (Z e) x = (1 / 2 : ℝ) • B x := by
    apply f.injective
    have h := orbit_hasDerivAt_zero inferInstance σ hσ f (γ e)
      (contMDiff_typeACoveredCompactPlaneRotation C hp e) (h₀ e) x
    rw [← finiteRepresentationDifferential_apply inferInstance σ hσ] at h
    have hfun : (fun t : ℝ ↦ f (σ (γ e t) x)) =
        fun t : ℝ ↦ Real.cos (t / 2) • f x + Real.sin (t / 2) • f (B x) := by
      funext t
      rw [evenCliffordCompact_rotation s C hp E ρ hs hE]
      simp [B, hfr]
    rw [hfun] at h
    have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (t / 2)) 0 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).div_const 2).cos
    have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (t / 2)) (1 / 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).div_const 2).sin
    simpa only [hfr, zero_smul, zero_add] using
      h.unique ((hcos.smul_const (f x)).add (hsin.smul_const (f (B x))))
  let D := imaginaryFiniteRepresentationDifferential inferInstance σ hσ (Z e)
  have hD : D = (Complex.I / 2) • B := by
    apply LinearMap.ext
    intro x
    rw [show D x = Complex.I • finiteRepresentationDifferential inferInstance σ hσ (Z e) x from rfl,
      hd, LinearMap.smul_apply, ← algebraMap_smul ℂ (1 / 2 : ℝ) (B x), smul_smul]
    norm_num [div_eq_mul_inv]
  have hD₂ : D * D = (1 / 4 : ℂ) • (1 : Module.End ℂ V) := by
    rw [hD, smul_mul_smul_comm, hB, smul_neg, ← neg_smul]
    congr 1
    rw [div_mul_div_comm, Complex.I_mul_I]
    norm_num
  obtain ⟨x, hx⟩ := hz.exists_hasEigenvector
  have hx₂ := hx.pow_apply 2
  rw [pow_two, hD₂, LinearMap.smul_apply, Module.End.one_apply, pow_two] at hx₂
  have hz₂ : z * z = (1 / 2 : ℂ) ^ 2 := by
    have h := smul_left_injective ℂ hx.2 hx₂.symm
    norm_num at h ⊢
    exact h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa only [pow_two] using hz₂) with h | h <;>
    rw [h] <;> norm_num

end Langlands.RealCoveringGroups
