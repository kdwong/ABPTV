import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalRankOne
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalFullPairedCompactProjection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GenuinePeriodicHalfIntegralWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactMultiplicityWeylAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationGeneration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCharacterDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TrivialSphericalPetiteType
import LanglandsLean.RepresentationTheory.RealCoveringGroups.MatrixInverseTransposeDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationProductPeriods
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRankOneAdjointRotation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalQuarterReflection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalCompactNormalizerImage
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicEndpointParity
import Mathlib.RepresentationTheory.Irreducible

/-! Rank-one compact weights and original contravariant multiplicities.

Full unverified draft. The final original algebraic application constructs
the nonlinear full turn and the actual quarter-turn Weyl comparison and
retains all four compact characters and both original inducing signs.
-/

noncomputable section

open Representation
open Langlands.ClassicalAndExceptionalGroups
open scoped ContDiff Manifold Topology Classical Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false
set_option autoImplicit false

local instance rankOneFDRepRealModule {H : Type*} [Group H] (ρ : FDRep ℂ H) : Module ℝ ρ :=
  Module.restrictScalars ℝ ℂ ρ
local instance rankOneFDRepScalarTower {H : Type*} [Group H] (ρ : FDRep ℂ H) : IsScalarTower ℝ ℂ ρ :=
  IsScalarTower.restrictScalars ℝ ℂ ρ

/-- A doubled compact weight in the rank-one petite range. -/
def IsTypeBRankOnePetiteDoubledWeight (m : ℤ) : Prop :=
  m = -3 ∨ m = -1 ∨ m = 1 ∨ m = 3

/-- The character along the normalized rotation with imaginary differential
`m / 2`. -/
def typeBRankOnePhase (m : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (-(m : ℂ) / 2 * Complex.I * (t : ℂ))

theorem typeBRankOnePhase_zero (m : ℤ) : typeBRankOnePhase m 0 = 1 := by
  simp [typeBRankOnePhase]

theorem typeBRankOnePhase_add (m : ℤ) (s t : ℝ) :
    typeBRankOnePhase m (s + t) = typeBRankOnePhase m s * typeBRankOnePhase m t := by
  simp only [typeBRankOnePhase, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem typeBRankOnePhase_minus_one_pi : typeBRankOnePhase (-1) Real.pi = Complex.I := by
  unfold typeBRankOnePhase
  convert Complex.exp_pi_div_two_mul_I using 1 <;> ring

theorem typeBRankOnePhase_one_pi : typeBRankOnePhase 1 Real.pi = -Complex.I := by
  have H : -(1 : ℂ) / 2 * Complex.I * (Real.pi : ℂ) =
      -((Real.pi : ℂ) / 2 * Complex.I) := by ring
  rw [typeBRankOnePhase, Int.cast_one, H, Complex.exp_neg, Complex.exp_pi_div_two_mul_I]
  simp

/-- Endomorphisms of an explicitly identified complex line are scalar. -/
theorem typeBRankOne_endomorphism_scalar
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (e : V ≃ₗ[ℂ] ℂ) (T : Module.End ℂ V) : ∃ c : ℂ, T = c • 1 := by
  let c := e (T (e.symm 1))
  refine ⟨c, ?_⟩
  ext v
  apply e.injective
  have hv : v = e v • e.symm 1 := by apply e.injective; simp
  conv_lhs => rw [hv]
  simp [c, mul_comm]

/-- Equality at the actual Cartan half-turn is the inducing congruence. -/
theorem typeBRankOnePhase_pi_eq_iff (m l : ℤ) :
    typeBRankOnePhase m Real.pi = typeBRankOnePhase l Real.pi ↔
      ∃ a : ℤ, m - l = 4 * a := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
    have him := congrArg Complex.im ha
    have hr : (m : ℝ) - l = 4 * (-(a : ℝ)) := by
      simp only [Complex.add_im, Complex.mul_im, Complex.div_ofNat_im,
        Complex.neg_im, Complex.neg_re, Complex.div_ofNat_re, Complex.intCast_im, Complex.intCast_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] at him
      norm_num at him
      nlinarith [Real.pi_pos]
    exact ⟨-a, by exact_mod_cast hr⟩
  · rintro ⟨a, ha⟩
    apply Complex.exp_eq_exp_iff_exists_int.mpr
    refine ⟨-a, ?_⟩
    have hc : (m : ℂ) - l = 4 * (a : ℂ) := by exact_mod_cast ha
    push_cast
    linear_combination -(Real.pi : ℂ) * Complex.I / 2 * hc

/-- The scalar of the actual quarter turn on the contravariant multiplicity. -/
theorem typeBRankOnePhase_quarter_multiplicity (m m₀ : ℤ)
    (hm : IsTypeBRankOnePetiteDoubledWeight m) (hm₀ : m₀ = -1 ∨ m₀ = 1)
    (hcong : ∃ a : ℤ, m - m₀ = 4 * a) :
    typeBRankOnePhase m₀ (Real.pi / 2) * typeBRankOnePhase m (-Real.pi / 2) =
      if m = m₀ then 1 else -1 := by
  have hphase : typeBRankOnePhase m₀ (Real.pi / 2) *
      typeBRankOnePhase m (-Real.pi / 2) =
      Complex.exp (((m - m₀ : ℤ) : ℂ) / 4 * (Real.pi : ℂ) * Complex.I) := by
    rw [typeBRankOnePhase, typeBRankOnePhase, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hphase]
  by_cases h : m = m₀
  · simp [h]
  · rw [if_neg h]
    obtain ⟨a, ha⟩ := hcong
    have hd : m - m₀ = 4 ∨ m - m₀ = -4 := by
      rcases hm with rfl | rfl | rfl | rfl <;>
        rcases hm₀ with rfl | rfl <;> omega
    rcases hd with hd | hd
    · rw [hd]
      norm_num only [Int.cast_ofNat, div_self (by norm_num : (4 : ℂ) ≠ 0), one_mul]
      exact Complex.exp_pi_mul_I
    · rw [hd]
      have he : (((-4 : ℤ) : ℂ) / 4 * (Real.pi : ℂ) * Complex.I) =
          -((Real.pi : ℂ) * Complex.I) := by norm_num
      rw [he, Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num

section OneDimensionalCompactTypes

variable {E H K V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

/-- A compact group parametrized by one rotation is abelian. -/
theorem typeBRankOne_commutative_of_rotation
    (γ : ℝ → K) (hadd : ∀ s t, γ (s + t) = γ s * γ t)
    (hsurj : Function.Surjective γ) : ∀ x y : K, x * y = y * x := by
  intro x y
  obtain ⟨s, rfl⟩ := hsurj x
  obtain ⟨t, rfl⟩ := hsurj y
  rw [← hadd, ← hadd, add_comm]

/-- Every irreducible complex representation of the rotation circle has
dimension one, on its actual representation space. -/
theorem typeBRankOne_irreducible_finrank
    (γ : ℝ → K) (hadd : ∀ s t, γ (s + t) = γ s * γ t)
    (hsurj : Function.Surjective γ) (hV : Module.Finite ℂ V)
    (ρ : Representation ℂ K V) [Representation.IsIrreducible ρ] : Module.finrank ℂ V = 1 := by
  letI := hV
  letI : IsMulCommutative K := IsMulCommutative.of_comm
    (typeBRankOne_commutative_of_rotation γ hadd hsurj)
  exact Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative ρ

set_option backward.isDefEq.respectTransparency false in
/-- Exhaustion of the genuine petite compact characters in rank one. The
rotation is the actual given curve; no auxiliary infinitesimal action is
substituted for its representation differential. -/
theorem typeBRankOne_petite_character_exhaustion
    (γ : ℝ → K) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h₀ : γ 0 = 1)
    (hadd : ∀ s t, γ (s + t) = γ s * γ t) (hsurj : Function.Surjective γ)
    (hper : γ (4 * Real.pi) = 1)
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hg : ρ (γ (2 * Real.pi)) = -1)
    (hlevel : ∀ z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (I := I) γ h₀)).HasEigenvalue z → ‖z‖ ≤ 2) :
    ∃ (m : ℤ) (e : V ≃ₗ[ℂ] ℂ), IsTypeBRankOnePetiteDoubledWeight m ∧
      ∀ (t : ℝ) (v : V), e (ρ (γ t) v) = typeBRankOnePhase m t * e v := by
  letI := hV
  have hdim := typeBRankOne_irreducible_finrank γ hadd hsurj hV ρ
  obtain ⟨f : ℂ ≃ₗ[ℂ] V⟩ := Module.nonempty_linearEquiv_of_finrank_eq_one hdim
  let e := f.symm
  let v : V := f 1
  have hv : v ≠ 0 := by simpa [v] using f.injective.ne (one_ne_zero : (1 : ℂ) ≠ 0)
  let A := imaginaryFiniteRepresentationDifferential hV ρ hρ
    (rootCompactGenerator (I := I) γ h₀)
  let z : ℂ := e (A v)
  have hsv (w : V) : w = (e w) • v := by
    apply e.injective
    simp [v, e]
  have hAv : A v = z • v := hsv (A v)
  have hz : A.HasEigenvalue z := Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr hAv, hv⟩
  obtain ⟨m, hodd, hm⟩ := genuine_four_pi_period_imaginary_eigenvalue hV ρ hρ
    γ hγ h₀ hadd hper hg z hz
  have hnorm := hlevel z hz
  rw [hm, norm_div, Complex.norm_intCast, Complex.norm_ofNat] at hnorm
  have hbound : |m| ≤ 4 := by
    exact_mod_cast (show |(m : ℝ)| ≤ 4 by linarith)
  have hmset : IsTypeBRankOnePetiteDoubledWeight m := by
    have hmod := Int.odd_iff.mp hodd
    unfold IsTypeBRankOnePetiteDoubledWeight
    rw [abs_le] at hbound
    omega
  have hDv : finiteOrbitDerivative hV ρ v (rootCompactGenerator (I := I) γ h₀) =
      (-(m : ℂ) / 2 * Complex.I) • v := by
    have H := congrArg (fun w : V ↦ -Complex.I • w) hAv
    rw [hm] at H
    change -Complex.I • (Complex.I • finiteOrbitDerivative hV ρ v
      (rootCompactGenerator (I := I) γ h₀)) = _ at H
    simpa [smul_smul, mul_comm, mul_left_comm, mul_assoc, neg_div, mul_neg, neg_smul] using H
  refine ⟨m, e, hmset, ?_⟩
  intro t w
  have H := oneParameter_apply_of_eigenvector hV ρ hρ γ hγ h₀ hadd v _ hDv t
  calc
    e (ρ (γ t) w) = e (ρ (γ t) ((e w) • v)) := congrArg (fun x ↦ e (ρ (γ t) x)) (hsv w)
    _ = typeBRankOnePhase m t * e w := by rw [map_smul, H, map_smul]; simp [typeBRankOnePhase, v, e, mul_comm]

end OneDimensionalCompactTypes

section CharacterExistence

variable {E H K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K]

/-- A smooth one-parameter subgroup whose tangent map is surjective fills
the connected compact group. -/
theorem typeBRankOne_rotation_surjective [FiniteDimensional ℝ E]
    [LieGroup I ∞ K] [BoundarylessManifold I K] [T2Space K]
    [ConnectedSpace K]
    (γ : ℝ → K) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h₀ : γ 0 = 1)
    (hadd : ∀ s t, γ (s + t) = γ s * γ t)
    (hd : Function.Surjective (mfderiv 𝓘(ℝ, ℝ) I γ 0)) :
    Function.Surjective γ := by
  let f : Multiplicative ℝ →* K :=
    { toFun := fun t ↦ γ t.toAdd
      map_one' := h₀
      map_mul' := fun s t ↦ hadd s.toAdd t.toAdd }
  letI : IsTopologicalGroup K := topologicalGroup_of_lieGroup I ∞
  have hfr : (f.range : Set K) = Set.range γ := by
    ext x
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨t.toAdd, ht⟩
    · rintro ⟨t, ht⟩
      exact ⟨Multiplicative.ofAdd t, ht⟩
  have hn : (f.range : Set K) ∈ 𝓝 (1 : K) := by
    rw [hfr]
    exact range_mem_nhds_of_surjective_mfderiv (f := γ) hγ h₀ hd
  have ho : IsOpen (f.range : Set K) := f.range.isOpen_of_mem_nhds (g := 1) hn
  have hsub := IsClopen.connectedComponent_subset
    ⟨f.range.isClosed_of_isOpen ho, ho⟩ f.range.one_mem
  intro x
  have hx : x ∈ connectedComponent (1 : K) := by
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    trivial
  obtain ⟨t, ht⟩ := hsub hx
  exact ⟨t.toAdd, ht⟩

variable (γ : ℝ → K) (h₀ : γ 0 = 1)
  (hadd : ∀ s t, γ (s + t) = γ s * γ t)
  (hsurj : Function.Surjective γ)
  (hker : ∀ t, γ t = 1 → ∃ a : ℤ, t = (a : ℝ) * (4 * Real.pi))

private def rankOneRotationHom : Multiplicative ℝ →* K :=
  { toFun := fun t ↦ γ t.toAdd
    map_one' := h₀
    map_mul' := fun s t ↦ hadd s.toAdd t.toAdd }

private def rankOnePhaseHom (m : ℤ) : Multiplicative ℝ →* ℂˣ :=
  { toFun := fun t ↦ Units.mk0 (typeBRankOnePhase m t.toAdd) (Complex.exp_ne_zero _)
    map_one' := Units.ext (typeBRankOnePhase_zero m)
    map_mul' := fun s t ↦ Units.ext (typeBRankOnePhase_add m s.toAdd t.toAdd) }

include hker in
private theorem rankOnePhase_kernel (m : ℤ) :
    (rankOneRotationHom γ h₀ hadd).ker ≤ (rankOnePhaseHom m).ker := by
  intro t ht
  obtain ⟨a, ha⟩ := hker t.toAdd ht
  apply Units.ext
  change typeBRankOnePhase m t.toAdd = 1
  rw [ha, typeBRankOnePhase]
  have he : -(m : ℂ) / 2 * Complex.I * (↑((a : ℝ) * (4 * Real.pi)) : ℂ) =
      (-(m * a) : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [he, Complex.exp_int_mul_two_pi_mul_I]

/-- Every integral doubled weight defines a character on the actual
rotation group by descent through its actual four-pi kernel. -/
def typeBRankOneCharacter (m : ℤ) : K →* ℂˣ :=
  (rankOneRotationHom γ h₀ hadd).liftOfSurjective
    (fun x ↦ let ⟨t, ht⟩ := hsurj x; ⟨Multiplicative.ofAdd t, ht⟩)
    ⟨rankOnePhaseHom m, rankOnePhase_kernel γ h₀ hadd hker m⟩

/-- The descended character retains the original normalized rotation
parameter. -/
theorem typeBRankOneCharacter_apply_rotation (m : ℤ) (t : ℝ) :
    (typeBRankOneCharacter γ h₀ hadd hsurj hker m (γ t) : ℂ) =
      typeBRankOnePhase m t := by
  have H := MonoidHom.liftOfRightInverse_comp_apply
    (rankOneRotationHom γ h₀ hadd)
    (Function.surjInv (show Function.Surjective (rankOneRotationHom γ h₀ hadd) from
      fun x ↦ let ⟨s, hs⟩ := hsurj x; ⟨Multiplicative.ofAdd s, hs⟩))
    (Function.rightInverse_surjInv _)
    ⟨rankOnePhaseHom m, rankOnePhase_kernel γ h₀ hadd hker m⟩
    (Multiplicative.ofAdd t)
  exact congrArg (fun u : ℂˣ ↦ (u : ℂ)) H

/-- Smoothness of the descended compact character follows from the local
diffeomorphism property of the actual rotation. -/
theorem typeBRankOneCharacter_smooth (m : ℤ)
    (hloc : IsLocalDiffeomorph 𝓘(ℝ, ℝ) I ∞ γ) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞
      (fun x ↦ (typeBRankOneCharacter γ h₀ hadd hsurj hker m x : ℂ)) := by
  let χ := typeBRankOneCharacter γ h₀ hadd hsurj hker m
  have hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun t ↦ (χ (γ t) : ℂ)) := by
    simp_rw [show ∀ t, (χ (γ t) : ℂ) = typeBRankOnePhase m t from
      typeBRankOneCharacter_apply_rotation γ h₀ hadd hsurj hker m]
    unfold typeBRankOnePhase
    exact (Complex.contDiff_exp.comp
      (contDiff_const.mul Complex.ofRealCLM.contDiff)).contMDiff
  intro x
  obtain ⟨t, rfl⟩ := hsurj x
  let h := hloc t
  have H := hc.contMDiffAt.comp (γ t) h.localInverse_contMDiffAt
  apply H.congr_of_eventuallyEq
  filter_upwards [h.localInverse_eventuallyEq_right] with y hy
  exact (congrArg (fun z ↦ (χ z : ℂ)) hy).symm

/-- The actual compact representation attached to the doubled weight. -/
def typeBRankOneCompactRepresentation (m : ℤ) : Representation ℂ K ℂ :=
  scalarCharacterTwist (typeBRankOneCharacter γ h₀ hadd hsurj hker m)
    (Representation.trivial ℂ K ℂ)

theorem typeBRankOneCompactRepresentation_rotation (m : ℤ) (t : ℝ) (v : ℂ) :
    typeBRankOneCompactRepresentation γ h₀ hadd hsurj hker m (γ t) v =
      typeBRankOnePhase m t • v := by
  simp [typeBRankOneCompactRepresentation, scalarCharacterTwist,
    typeBRankOneCharacter_apply_rotation]

theorem typeBRankOneCompactRepresentation_smooth (m : ℤ)
    (hloc : IsLocalDiffeomorph 𝓘(ℝ, ℝ) I ∞ γ) :
    IsSmoothFiniteRepresentation (I := I) inferInstance
      (typeBRankOneCompactRepresentation γ h₀ hadd hsurj hker m) :=
  isSmoothFiniteRepresentation_scalarCharacterTwist _
    (typeBRankOneCharacter_smooth γ h₀ hadd hsurj hker m hloc)
    inferInstance _ trivialComplexRepresentation_smooth

/-- A one-dimensional character is irreducible on its actual complex
carrier. -/
theorem typeBRankOneCompactRepresentation_irreducible (m : ℤ) :
    Representation.IsIrreducible (typeBRankOneCompactRepresentation γ h₀ hadd hsurj hker m) := by
  let ρ := typeBRankOneCompactRepresentation γ h₀ hadd hsurj hker m
  letI : Nontrivial (Subrepresentation ρ) := ⟨⊥, ⊤, fun h ↦
    bot_ne_top (congrArg Subrepresentation.toSubmodule h)⟩
  refine ⟨fun P ↦ ?_⟩
  by_cases h : P.toSubmodule = ⊥
  · exact Or.inl (Subrepresentation.toSubmodule_injective h)
  · right
    apply Subrepresentation.toSubmodule_injective
    obtain ⟨v, hv, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    have hone : (1 : ℂ) ∈ P.toSubmodule := by
      simpa [smul_eq_mul, hne] using P.toSubmodule.smul_mem v⁻¹ hv
    apply top_unique
    intro z _
    simpa using P.toSubmodule.smul_mem z hone

/-- Every odd doubled weight is genuine at the actual full-turn covering
element. -/
theorem typeBRankOneCompactRepresentation_genuine (m : ℤ) (hm : Odd m) :
    typeBRankOneCompactRepresentation γ h₀ hadd hsurj hker m (γ (2 * Real.pi)) = -1 := by
  obtain ⟨a, ha⟩ := hm
  have hphase : typeBRankOnePhase m (2 * Real.pi) = -1 := by
    unfold typeBRankOnePhase
    have he : -(m : ℂ) / 2 * Complex.I * (↑(2 * Real.pi) : ℂ) =
        (-a : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) - (Real.pi : ℂ) * Complex.I := by
      rw [ha]
      push_cast
      ring
    rw [he, sub_eq_add_neg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  ext v
  rw [typeBRankOneCompactRepresentation_rotation, hphase]
  simp

set_option backward.isDefEq.respectTransparency false in
/-- The representation differential of the descended character is exactly
the scalar prescribed by its doubled weight. -/
theorem typeBRankOneCompactRepresentation_imaginaryDifferential
    (m : ℤ) (hloc : IsLocalDiffeomorph 𝓘(ℝ, ℝ) I ∞ γ)
    (hρ : IsSmoothFiniteRepresentation (I := I) inferInstance
      (typeBRankOneCompactRepresentation γ h₀ hadd hsurj hker m)) :
    imaginaryFiniteRepresentationDifferential inferInstance
      (typeBRankOneCompactRepresentation γ h₀ hadd hsurj hker m) hρ
      (rootCompactGenerator (I := I) γ h₀) = ((m : ℂ) / 2) • 1 := by
  let ρ := typeBRankOneCompactRepresentation γ h₀ hadd hsurj hker m
  let d : ℂ := -(m : ℂ) / 2 * Complex.I
  apply LinearMap.ext
  intro v
  have ho := orbit_hasDerivAt_zero inferInstance ρ hρ
    (LinearEquiv.refl ℂ ℂ) γ hloc.contMDiff h₀ v
  have he := (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul d).cexp).smul_const v
  have hf : (fun t ↦ ρ (γ t) v) =
      fun t : ℝ ↦ Complex.exp (d * (t : ℂ)) • v := by
    funext t
    exact typeBRankOneCompactRepresentation_rotation γ h₀ hadd hsurj hker m t v
  change HasDerivAt (fun t ↦ ρ (γ t) v) _ 0 at ho
  rw [hf] at ho
  have hd : finiteOrbitDerivative inferInstance ρ v
      (rootCompactGenerator (I := I) γ h₀) = d • v := by
    simpa using ho.unique he
  rw [imaginaryFiniteRepresentationDifferential_apply, hd, smul_smul]
  change (Complex.I * d) * v = ((m : ℂ) / 2) * v
  congr 1
  dsimp [d]
  linear_combination -(m : ℂ) / 2 * Complex.I_mul_I

/-- All four listed compact characters are genuine, irreducible and
petite for the actual normalized rotation. -/
theorem typeBRankOneCompactRepresentation_petite
    (m : ℤ) (hm : IsTypeBRankOnePetiteDoubledWeight m)
    (hloc : IsLocalDiffeomorph 𝓘(ℝ, ℝ) I ∞ γ) :
    let ρ := typeBRankOneCompactRepresentation γ h₀ hadd hsurj hker m
    Representation.IsIrreducible ρ ∧ ρ (γ (2 * Real.pi)) = -1 ∧
      ∃ hs : IsSmoothFiniteRepresentation (I := I) inferInstance ρ,
        ∀ z, (imaginaryFiniteRepresentationDifferential inferInstance ρ hs
          (rootCompactGenerator (I := I) γ h₀)).HasEigenvalue z → ‖z‖ ≤ 2 := by
  intro ρ
  have ho : Odd m := by rcases hm with rfl | rfl | rfl | rfl <;> norm_num
  let hs := typeBRankOneCompactRepresentation_smooth γ h₀ hadd hsurj hker m hloc
  refine ⟨typeBRankOneCompactRepresentation_irreducible γ h₀ hadd hsurj hker m,
    typeBRankOneCompactRepresentation_genuine γ h₀ hadd hsurj hker m ho, hs, ?_⟩
  intro z hz
  obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
  have H := hv.apply_eq_smul
  rw [typeBRankOneCompactRepresentation_imaginaryDifferential
    γ h₀ hadd hsurj hker m hloc hs] at H
  have he : (m : ℂ) / 2 = z := by
    exact mul_right_cancel₀ hv.2 (show (m : ℂ) / 2 * v = z * v from H)
  rw [← he]
  rcases hm with rfl | rfl | rfl | rfl <;>
    norm_num [norm_div, Complex.norm_intCast]

/-- Distinct doubled weights give inequivalent representations of the full
actual compact group. -/
theorem typeBRankOneCompactRepresentation_equiv_iff (m l : ℤ)
    (hloc : IsLocalDiffeomorph 𝓘(ℝ, ℝ) I ∞ γ) :
    Nonempty (Representation.Equiv
      (typeBRankOneCompactRepresentation γ h₀ hadd hsurj hker m)
      (typeBRankOneCompactRepresentation γ h₀ hadd hsurj hker l)) ↔ m = l := by
  constructor
  · rintro ⟨T⟩
    let hm := typeBRankOneCompactRepresentation_smooth γ h₀ hadd hsurj hker m hloc
    let hl := typeBRankOneCompactRepresentation_smooth γ h₀ hadd hsurj hker l hloc
    have H := imaginaryFiniteRepresentationDifferential_intertwines
      inferInstance inferInstance _ _ hm hl T (rootCompactGenerator (I := I) γ h₀) 1
    rw [typeBRankOneCompactRepresentation_imaginaryDifferential
      γ h₀ hadd hsurj hker m hloc hm,
      typeBRankOneCompactRepresentation_imaginaryDifferential
      γ h₀ hadd hsurj hker l hloc hl] at H
    have hT : T.toLinearEquiv (1 : ℂ) ≠ 0 := by
      simpa using T.toLinearEquiv.injective.ne (one_ne_zero : (1 : ℂ) ≠ 0)
    have he : (m : ℂ) / 2 = (l : ℂ) / 2 := by
      apply mul_right_cancel₀ hT
      change T.toLinearEquiv (((m : ℂ) / 2) • (1 : ℂ)) =
        ((l : ℂ) / 2) • T.toLinearEquiv (1 : ℂ) at H
      rw [T.toLinearEquiv.map_smul] at H
      simpa only [smul_eq_mul] using H
    exact_mod_cast (show (m : ℂ) = l by linear_combination 2 * he)
  · rintro rfl
    exact ⟨Representation.Equiv.refl _⟩

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V]
  [IsScalarTower ℝ ℂ V]

/-- Every irreducible genuine petite compact representation is equivalent,
on the entire actual compact group, to precisely one of the four constructed
characters. -/
theorem existsUnique_typeBRankOneCompactRepresentation
    (hloc : IsLocalDiffeomorph 𝓘(ℝ, ℝ) I ∞ γ)
    (hper : γ (4 * Real.pi) = 1)
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hg : ρ (γ (2 * Real.pi)) = -1)
    (hlevel : ∀ z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (I := I) γ h₀)).HasEigenvalue z → ‖z‖ ≤ 2) :
    ∃! m : ℤ, IsTypeBRankOnePetiteDoubledWeight m ∧
      Nonempty (Representation.Equiv ρ
        (typeBRankOneCompactRepresentation γ h₀ hadd hsurj hker m)) := by
  obtain ⟨m, e, hm, he⟩ := typeBRankOne_petite_character_exhaustion γ hloc.contMDiff
    h₀ hadd hsurj hper hV ρ hρ hg hlevel
  have T : Representation.Equiv ρ
      (typeBRankOneCompactRepresentation γ h₀ hadd hsurj hker m) :=
    Representation.Equiv.mk e (fun x ↦ LinearMap.ext fun v ↦ by
      obtain ⟨t, rfl⟩ := hsurj x
      change e (ρ (γ t) v) =
        typeBRankOneCompactRepresentation γ h₀ hadd hsurj hker m (γ t) (e v)
      rw [typeBRankOneCompactRepresentation_rotation]
      exact he t v)
  refine ⟨m, ⟨hm, ⟨T⟩⟩, ?_⟩
  intro l hl
  exact (typeBRankOneCompactRepresentation_equiv_iff γ h₀ hadd hsurj hker l m hloc).mp
    ⟨hl.2.some.symm.trans T⟩

end CharacterExistence

section CyclicCartan

variable {M V F : Type*} [Group M] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup F] [Module ℂ F]

/-- Intertwining a generator of a cyclic Cartan intertwines its full action. -/
theorem typeBRankOne_intertwines_of_generator
    (g : M) (hgen : Subgroup.closure ({g} : Set M) = ⊤)
    (ρ : Representation ℂ M V) (σ : Representation ℂ M F)
    (T : V →ₗ[ℂ] F) (hT : ∀ v, T (ρ g v) = σ g (T v)) :
    ∀ x v, T (ρ x v) = σ x (T v) := by
  intro x
  have hx : x ∈ Subgroup.closure ({g} : Set M) := by rw [hgen]; exact Subgroup.mem_top x
  refine Subgroup.closure_induction («p» := fun x _ ↦ ∀ v, T (ρ x v) = σ x (T v))
    ?_ ?_ ?_ ?_ hx
  · intro y hy
    have : y = g := Set.mem_singleton_iff.mp hy
    subst y
    exact hT
  · intro v
    simp only [map_one, Module.End.one_apply]
  · intro y z _ _ hy hz v
    simp only [map_mul, Module.End.mul_apply, hy, hz]
  · intro y _ hy v
    have he := hy (ρ y⁻¹ v)
    change T ((ρ y * ρ y⁻¹) v) = σ y (T (ρ y⁻¹ v)) at he
    rw [← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at he
    have he' := congrArg (σ y⁻¹) he
    change σ y⁻¹ (T v) = (σ y⁻¹ * σ y) (T (ρ y⁻¹ v)) at he'
    rw [← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at he'
    exact he'.symm

end CyclicCartan

section OriginalMultiplicity

variable {G V F : Type*} [Group G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup F] [Module ℂ F]
  (A K : Subgroup G) (δ : Representation ℂ ↥(A ⊓ K) F)
  (μ : Representation ℂ K V) (μ₀ : Representation ℂ K F)
  (hδ : μ₀.comp (Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K)) = δ)

local notation "iM" => Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K)
local notation "N" => (K ⊓ Subgroup.normalizer (A : Set G) : Subgroup G)
local notation "D" => A.subgroupOf N
local notation "iN" => Subgroup.inclusion (inf_le_left : N ≤ K)

/-- The actual contravariant Weyl action is scalar at a quarter turn when
the source and the canonical target are the indicated compact characters. -/
theorem typeBRankOne_original_quarter_action
    (γ : ℝ → K) (m m₀ : ℤ)
    (hμ : ∀ t v, μ (γ t) v = typeBRankOnePhase m t • v)
    (hμ₀ : ∀ t v, μ₀ (γ t) v = typeBRankOnePhase m₀ t • v)
    (q : N) (hq : iN q = γ (Real.pi / 2))
    (hqinv : iN q⁻¹ = γ (-Real.pi / 2))
    (hm : IsTypeBRankOnePetiteDoubledWeight m) (hm₀ : m₀ = -1 ∨ m₀ = 1)
    (hc : ∃ a : ℤ, m - m₀ = 4 * a) :
    compactMultiplicityRepresentation («μ» := μ) hδ (QuotientGroup.mk q) =
      (if m = m₀ then (1 : ℂ) else -1) • 1 := by
  ext f v
  change (compactMultiplicityRepresentation («μ» := μ) hδ (QuotientGroup.mk q) f) v =
    (if m = m₀ then (1 : ℂ) else -1) • f v
  rw [compactMultiplicityRepresentation_apply, hq, hqinv, hμ, map_smul, hμ₀,
    smul_smul]
  rw [typeBRankOnePhase_quarter_multiplicity m m₀ hm hm₀ hc]

/-- Different scalars on the actual Cartan generator exclude an inducing
occurrence on the original Cartan, without changing its group. -/
theorem typeBRankOne_original_nonoccurrence
    (g : ↥(A ⊓ K)) (a b : ℂ) (hab : a ≠ b)
    (hμ : ∀ v, μ (iM g) v = a • v) (hδg : ∀ v, δ g v = b • v) :
    Subsingleton (CompactMultiplicity A K δ μ) := by
  suffices hz : ∀ f : CompactMultiplicity A K δ μ, f = 0 from
    ⟨fun f h ↦ (hz f).trans (hz h).symm⟩
  intro f
  ext v
  have H := IntertwiningMap.isIntertwining (μ.comp iM) δ f g v
  change f (μ (iM g) v) = δ g (f v) at H
  rw [hμ, map_smul, hδg] at H
  have Hzero : (a - b) • f v = 0 := by rw [sub_smul, H, sub_self]
  exact (smul_eq_zero.mp Hzero).resolve_left (sub_ne_zero.mpr hab)

variable (γ : ℝ → K) (m m₀ : ℤ)
  (hμ : ∀ t v, μ (γ t) v = typeBRankOnePhase m t • v)
  (hμ₀ : ∀ t v, μ₀ (γ t) v = typeBRankOnePhase m₀ t • v)
  (g : ↥(A ⊓ K))
  (hg : Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K) g = γ Real.pi)
  (hgen : Subgroup.closure ({g} : Set ↥(A ⊓ K)) = ⊤)

include hδ hμ hμ₀ hg hgen in
/-- When the inducing congruence holds, every linear map on the two
one-dimensional character spaces is an actual original Cartan intertwiner. -/
theorem typeBRankOne_original_all_linear_maps_intertwine
    (hc : ∃ a : ℤ, m - m₀ = 4 * a) (T : V →ₗ[ℂ] F) :
    ∀ x v, T ((μ.comp iM) x v) = δ x (T v) := by
  apply typeBRankOne_intertwines_of_generator g hgen (μ.comp iM) δ T
  intro v
  change T (μ (iM g) v) = δ g (T v)
  have hphase := (typeBRankOnePhase_pi_eq_iff m m₀).mpr hc
  have hres : δ g (T v) = μ₀ (iM g) (T v) :=
    (LinearMap.congr_fun (DFunLike.congr_fun hδ g) (T v)).symm
  rw [hres, hg, hμ, map_smul, hμ₀, hphase]

/-- An explicit equivalence of the actual original multiplicity with the
one-dimensional scalar space whenever the inducing congruence holds. -/
def typeBRankOne_originalMultiplicityEquiv
    (eV : V ≃ₗ[ℂ] ℂ) (eF : F ≃ₗ[ℂ] ℂ)
    (hc : ∃ a : ℤ, m - m₀ = 4 * a) : CompactMultiplicity A K δ μ ≃ₗ[ℂ] ℂ := by
  let T : V ≃ₗ[ℂ] F := eV.trans eF.symm
  let f₀ : CompactMultiplicity A K δ μ :=
    ⟨T.toLinearMap, fun x ↦ LinearMap.ext fun v ↦
      typeBRankOne_original_all_linear_maps_intertwine A K δ μ μ₀ hδ
        γ m m₀ hμ hμ₀ g hg hgen hc T.toLinearMap x v⟩
  refine
    { toFun := fun f ↦ eF (f (eV.symm 1))
      invFun := fun c ↦ c • f₀
      left_inv := ?_
      right_inv := ?_
      map_add' := by intro f h; simp
      map_smul' := by intro c f; simp }
  · intro f
    ext v
    apply eF.injective
    have hv : v = eV v • eV.symm 1 := by apply eV.injective; simp
    change eF ((eF (f (eV.symm 1))) • T v) = eF (f v)
    rw [hv, map_smul, map_smul, map_smul]
    simp [T, mul_comm, mul_left_comm, mul_assoc]
  · intro c
    change eF (c • T (eV.symm 1)) = c
    simp [T]

include hδ hμ hμ₀ hg hgen in
/-- Nonzero original inducing multiplicity is precisely the congruence
modulo four in doubled weights. -/
theorem typeBRankOne_original_occurrence_iff
    (eV : V ≃ₗ[ℂ] ℂ) (eF : F ≃ₗ[ℂ] ℂ) :
    (∃ f : CompactMultiplicity A K δ μ, f ≠ 0) ↔
      ∃ a : ℤ, m - m₀ = 4 * a := by
  constructor
  · rintro ⟨f, hf⟩
    by_contra hc
    have hne : typeBRankOnePhase m Real.pi ≠ typeBRankOnePhase m₀ Real.pi :=
      fun h ↦ hc ((typeBRankOnePhase_pi_eq_iff m m₀).mp h)
    letI : Subsingleton (CompactMultiplicity A K δ μ) :=
      typeBRankOne_original_nonoccurrence A K δ μ g _ _ hne
        (fun v ↦ by simpa only [hg] using hμ Real.pi v)
        (fun v ↦ (LinearMap.congr_fun (DFunLike.congr_fun hδ g) v).symm.trans
          (by simpa only [MonoidHom.comp_apply, hg] using hμ₀ Real.pi v))
    exact hf (Subsingleton.elim _ _)
  · intro hc
    let L := typeBRankOne_originalMultiplicityEquiv A K δ μ μ₀ hδ
      γ m m₀ hμ hμ₀ g hg hgen eV eF hc
    refine ⟨L.symm 1, ?_⟩
    intro hzero
    have H := congrArg L hzero
    simpa using H

include hδ hμ hμ₀ hg hgen in
/-- The original multiplicity has dimension one in the stated congruence
class, and dimension zero outside that class. -/
theorem typeBRankOne_original_multiplicity_finrank
    [Module.Finite ℂ V] [Module.Finite ℂ F]
    (eV : V ≃ₗ[ℂ] ℂ) (eF : F ≃ₗ[ℂ] ℂ) :
    Module.finrank ℂ (CompactMultiplicity A K δ μ) =
      if ∃ a : ℤ, m - m₀ = 4 * a then 1 else 0 := by
  classical
  split_ifs with hc
  · simpa using (typeBRankOne_originalMultiplicityEquiv A K δ μ μ₀ hδ
      γ m m₀ hμ hμ₀ g hg hgen eV eF hc).finrank_eq
  · have hz : ∀ f : CompactMultiplicity A K δ μ, f = 0 := by
      intro f
      by_contra hf
      exact hc ((typeBRankOne_original_occurrence_iff A K δ μ μ₀ hδ
        γ m m₀ hμ hμ₀ g hg hgen eV eF).mp ⟨f, hf⟩)
    letI : Subsingleton (CompactMultiplicity A K δ μ) :=
      ⟨fun f h ↦ (hz f).trans (hz h).symm⟩
    exact Module.finrank_zero_of_subsingleton

/-- The full original Weyl representation is trivial for the canonical
compact character and is the nontrivial character for the other compact
character in the same inducing congruence class. The character `sgn` is
specified on the generating actual quarter-turn class. -/
def typeBRankOne_originalWeylMultiplicityEquiv
    (eV : V ≃ₗ[ℂ] ℂ) (eF : F ≃ₗ[ℂ] ℂ)
    (q : N) (hq : iN q = γ (Real.pi / 2))
    (hqinv : iN q⁻¹ = γ (-Real.pi / 2))
    (hWgen : Subgroup.closure ({QuotientGroup.mk q} : Set (N ⧸ D)) = ⊤)
    (sgn : (N ⧸ D) →* ℂˣ) (hsgn : (sgn (QuotientGroup.mk q) : ℂ) = -1)
    (hm : IsTypeBRankOnePetiteDoubledWeight m) (hm₀ : m₀ = -1 ∨ m₀ = 1)
    (hc : ∃ a : ℤ, m - m₀ = 4 * a) : Representation.Equiv
      (compactMultiplicityRepresentation («μ» := μ) hδ)
      (scalarCharacterTwist (if m = m₀ then 1 else sgn)
        (Representation.trivial ℂ (N ⧸ D) ℂ)) := by
  classical
  let L := typeBRankOne_originalMultiplicityEquiv A K δ μ μ₀ hδ
    γ m m₀ hμ hμ₀ g hg hgen eV eF hc
  let ν := scalarCharacterTwist (if m = m₀ then 1 else sgn)
    (Representation.trivial ℂ (N ⧸ D) ℂ)
  refine Representation.Equiv.mk L ?_
  have H := typeBRankOne_original_quarter_action A K δ μ μ₀ hδ γ m m₀
    hμ hμ₀ q hq hqinv hm hm₀ hc
  have Hν (c : ℂ) : ν (QuotientGroup.mk q) c =
      (if m = m₀ then (1 : ℂ) else -1) • c := by
    by_cases h : m = m₀
    · simp [ν, h, scalarCharacterTwist]
    · simp [ν, h, scalarCharacterTwist, hsgn]
  have Hgen (f : CompactMultiplicity A K δ μ) :
      L (compactMultiplicityRepresentation («μ» := μ) hδ (QuotientGroup.mk q) f) =
        ν (QuotientGroup.mk q) (L f) := by
    rw [H, Hν]
    exact L.map_smul _ f
  have Hall := typeBRankOne_intertwines_of_generator (QuotientGroup.mk q) hWgen
    (compactMultiplicityRepresentation («μ» := μ) hδ) ν L.toLinearMap Hgen
  intro w
  exact LinearMap.ext (Hall w)

end OriginalMultiplicity

section RotationLocalDiffeomorphism

variable {E H K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K] [LieGroup I ∞ K]
  [BoundarylessManifold I K] [T2Space K]

set_option backward.isDefEq.respectTransparency false in
/-- A smooth rotation with bijective actual tangent map is a local
diffeomorphism at every parameter. -/
theorem typeBRankOne_rotation_localDiffeomorph
    (γ : ℝ → K) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h₀ : γ 0 = 1)
    (hadd : ∀ s t, γ (s + t) = γ s * γ t)
    (hd : Function.Bijective (mfderiv 𝓘(ℝ, ℝ) I γ 0)) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ) I ∞ γ := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let d : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ) I γ 0
  have hd' : Function.Bijective d := hd
  let L : ℝ ≃L[ℝ] E := (LinearEquiv.ofBijective d.toLinearMap hd').toContinuousLinearEquiv
  have hc : fderiv ℝ (fun t ↦ extChartAt I (γ 0) (γ t)) 0 = L := by
    rw [← mfderiv_eq_fderiv]
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ((extChartAt I (γ 0)) ∘ γ) 0 = (L : ℝ →L[ℝ] E)
    rw [mfderiv_comp (I' := I) (x := (0 : ℝ))
      ((contMDiffAt_extChartAt (n := ∞)).mdifferentiableAt (by simp))
      (hγ.mdifferentiableAt (by simp)), mfderiv_extChartAt_self]
    rfl
  obtain ⟨Φ, hΦ₀, hΦ⟩ :=
    LieGroups.Manifold.exists_partialDiffeomorph_of_chart_fderiv hγ L hc
  intro t
  let DL : Diffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞ :=
    { toEquiv := Equiv.addRight (-t)
      contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
      contMDiff_invFun := (contDiff_id.sub contDiff_const).contMDiff }
  let DR : Diffeomorph I I K K ∞ :=
    { toEquiv := Equiv.mulLeft (γ t)
      contMDiff_toFun := contMDiff_mul_left
      contMDiff_invFun := contMDiff_mul_left }
  let Ω := (DL.toPartialDiffeomorph.trans Φ).trans DR.toPartialDiffeomorph
  refine ⟨Ω, ⟨⟨Set.mem_univ t, ?_⟩, Set.mem_univ _⟩, ?_⟩
  · change t + -t ∈ Φ.source
    simpa only [add_neg_cancel] using hΦ₀
  · intro s hs
    have hsΦ : s + -t ∈ Φ.source := hs.1.2
    have hΦs : γ (s + -t) = Φ (s + -t) := hΦ hsΦ
    change γ s = γ t * Φ (s + -t)
    rw [← hΦs, ← hadd]
    congr 1
    ring

end RotationLocalDiffeomorphism

section WeylGroupOfOrderTwo

variable {W : Type*} [Group W]

/-- A group generated by one nonidentity involution has precisely its
identity and that involution as elements. -/
theorem typeBRankOne_weyl_cases (q : W) (hq : q^2 = 1)
    (hgen : Subgroup.closure ({q} : Set W) = ⊤) : ∀ w : W, w = 1 ∨ w = q := by
  have hi : q⁻¹ = q := (eq_inv_of_mul_eq_one_left (by simpa only [pow_two] using hq)).symm
  intro w
  have hw : w ∈ Subgroup.closure ({q} : Set W) := by rw [hgen]; exact Subgroup.mem_top w
  refine Subgroup.closure_induction («p» := fun w _ ↦ w = 1 ∨ w = q) ?_ ?_ ?_ ?_ hw
  · intro x hx
    exact Or.inr (Set.mem_singleton_iff.mp hx)
  · exact Or.inl rfl
  · intro x y _ _ hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      simp [← pow_two, hq]
  · intro x _ hx
    rcases hx with rfl | rfl
    · exact Or.inl inv_one
    · exact Or.inr hi

open scoped Classical in
/-- The nontrivial character of the original rank-one Weyl group, specified
on its actual nonidentity quarter-turn class. -/
def typeBRankOneWeylSign (q : W) (hq : q^2 = 1) (hne : q ≠ 1)
    (hgen : Subgroup.closure ({q} : Set W) = ⊤) : W →* ℂˣ where
  toFun w := if w = 1 then 1 else -1
  map_one' := by simp
  map_mul' x y := by
    classical
    rcases typeBRankOne_weyl_cases q hq hgen x with hx | hx <;>
      rcases typeBRankOne_weyl_cases q hq hgen y with hy | hy <;>
      simp [hx, hy, hne, ← pow_two, hq]

theorem typeBRankOneWeylSign_quarter (q : W) (hq : q^2 = 1) (hne : q ≠ 1)
    (hgen : Subgroup.closure ({q} : Set W) = ⊤) :
    (typeBRankOneWeylSign q hq hne hgen q : ℂ) = -1 := by
  simp [typeBRankOneWeylSign, hne]

end WeylGroupOfOrderTwo

section RootWeylGeneration

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- The root reflections, regarded as elements of the Weyl group, generate
that Weyl group. -/
theorem typeBRankOne_rootReflections_generate (P : RootPairing ι R M N) :
    Subgroup.closure (Set.range (RootPairing.weylGroup.ofIdx P)) = ⊤ := by
  let H := Subgroup.closure (Set.range (RootPairing.weylGroup.ofIdx P))
  apply top_unique
  rintro ⟨w, hw⟩ _
  refine RootPairing.weylGroup.induction P
    (pred := fun w hw ↦ (⟨w, hw⟩ : P.weylGroup) ∈ H) ?_ ?_ ?_ hw
  · intro i
    exact Subgroup.subset_closure ⟨i, rfl⟩
  · exact H.one_mem
  · intro x y hx hy hX hY
    exact H.mul_mem hX hY

end RootWeylGeneration

end Langlands.RealCoveringGroups
