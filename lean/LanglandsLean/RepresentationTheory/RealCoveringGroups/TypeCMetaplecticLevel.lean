import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCCompactRootDeterminant
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCCompactPhaseDimension

/-!
Home node: unitary_shimura.metaplectic_determinant_twists.

# The metaplectic level condition in symplectic coordinates
-/

noncomputable section

open Matrix Module
open scoped ContDiff Manifold Matrix.Norms.Operator TensorProduct

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false
attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} {EU HU U E H V R : Type*}
  [NormedAddCommGroup EU] [NormedSpace ℝ EU] [TopologicalSpace HU]
  {IU : ModelWithCorners ℝ EU HU} [Group U] [TopologicalSpace U] [ChartedSpace HU U]
  [LieGroup IU ∞ U]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [ChartedSpace H ↥(symplecticOrthogonalSubgroup (Fin (n + 1)))]
  [LieGroup I ∞ ↥(symplecticOrthogonalSubgroup (Fin (n + 1)))]
  [T2Space ↥(symplecticOrthogonalSubgroup (Fin (n + 1)))]
  [ConnectedSpace ↥(symplecticOrthogonalSubgroup (Fin (n + 1)))]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

local notation "J" => Fin (n + 1)
local notation "K" => ↥(symplecticOrthogonalSubgroup J)
local notation "𝔨" => GroupLieAlgebra I K
local notation "β" => (typeCCompactCoordinatePhase (ι := J))
local notation "Z" => (fun i : J ↦ rootCompactGenerator (I := I) (β i)
  (typeCCompactCoordinatePhase_zero i))
local notation "root" => (symplecticMatrixRootVector (ι := J))

local instance : LieGroup I (minSmoothness ℝ 3) K :=
  LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)

private theorem phase_add (i : J) (s t : ℝ) : β i (s + t) = β i s * β i t := by
  change typeCCompactPhases (Multiplicative.ofAdd (Pi.single i (s + t))) = _
  rw [Pi.single_add]
  exact typeCCompactPhases.map_mul _ _

private theorem phase_period (i : J) : β i (2 * Real.pi) = 1 :=
  Subtype.ext (symplecticCoordinateRotation_period i)

private theorem norm_shifted_intCast_le_two_iff (positive : Bool) (k : ℤ) :
    ‖(k : ℂ) + (if positive then 1 else -1) / 2‖ ≤ 2 ↔
      |2 * k + (if positive then 1 else -1)| ≤ (4 : ℤ) := by
  let s : ℤ := if positive then 1 else -1
  have hc : (if positive then (1 : ℂ) else -1) = (s : ℂ) := by cases positive <;> simp [s]
  have hr : ((k : ℂ) + (s : ℂ) / 2) = ((k : ℝ) + (s : ℝ) / 2 : ℝ) := by push_cast; rfl
  have he : (|2 * k + s| : ℤ) ≤ 4 ↔ |2 * (k : ℝ) + (s : ℝ)| ≤ 4 := by exact_mod_cast Iff.rfl
  rw [hc, hr, Complex.norm_real, Real.norm_eq_abs, he]
  rw [abs_le, abs_le]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

private theorem exp_imaginarySlope_injective (a b : ℤ)
    (h : ∀ t : ℝ, Complex.exp (-(a : ℂ) * Complex.I * (t : ℂ)) =
      Complex.exp (-(b : ℂ) * Complex.I * (t : ℂ))) : a = b := by
  have hd (c : ℤ) : HasDerivAt
      (fun t : ℝ ↦ Complex.exp (-(c : ℂ) * Complex.I * (t : ℂ))) (-(c : ℂ) * Complex.I) 0 := by
    have hlin := (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul (-(c : ℂ) * Complex.I)
    simpa using hlin.cexp
  have hab := (hd a).unique ((funext h).symm ▸ hd b)
  exact_mod_cast neg_injective (mul_right_cancel₀ Complex.I_ne_zero hab)

private theorem norm_phase_reverse (positive : Bool) (z : ℂ) :
    ‖-z + (if positive then (-1 : ℂ) else 1) / 2‖ =
      ‖z + (if positive then (1 : ℂ) else -1) / 2‖ := by
  cases positive
  · change ‖-z + 1 / 2‖ = ‖z + (-1) / 2‖
    rw [show -z + 1 / 2 = -(z + (-1) / 2) by ring, norm_neg]
  · change ‖-z + (-1) / 2‖ = ‖z + 1 / 2‖
    rw [show -z + (-1) / 2 = -(z + 1 / 2) by ring, norm_neg]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- For a determinant half-character, the level-two condition is equivalent
to the linear level-two condition and the translated bound on the highest
weight. Each coordinate phase must occur among the projected root rotations,
with either orientation.

Blueprint: unitary_shimura.metaplectic_determinant_twists
-/
theorem typeC_halfDeterminant_petite_iff
    (p : U →* K) (hp : ContMDiff IU I ∞ p)
    (hV : Module.Finite ℂ V) (τ : Representation ℂ K V) [Representation.IsIrreducible τ]
    (hτ : IsSmoothFiniteRepresentation (I := I) hV τ)
    (χ : U →* ℂˣ) (hχ : Continuous χ) (positive : Bool)
    (hsq : ∀ u, (χ u : ℂ) ^ 2 = if positive then (symplecticCompactDeterminant J (p u) : ℂ)
      else ((symplecticCompactDeterminant J (p u) : ℂ))⁻¹)
    (hμ : IsSmoothFiniteRepresentation (I := IU) hV (scalarCharacterTwist χ (τ.comp p)))
    (γ : R → ℝ → U) (hγ : ∀ j, ContMDiff 𝓘(ℝ, ℝ) IU ∞ (γ j))
    (h₀ : ∀ j, γ j 0 = 1) (hadd : ∀ j s t, γ j (s + t) = γ j s * γ j t)
    (hper : ∀ j, p (γ j (2 * Real.pi)) = 1)
    (l r : R → J ⊕ J) (hlr : ∀ j, l j ≠ r j) (c : R → ℝ) (hc : ∀ j, c j ≠ 0)
    (hexp : ∀ j t, (p (γ j t)).val.val = NormedSpace.exp (t •
      (c j • root (l j) (r j) - (c j)⁻¹ • root (r j) (l j))))
    (hphase : ∀ i : J, ∃ j, p ∘ γ j = β i ∨ p ∘ γ j = fun t ↦ β i (-t))
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (β i))
    (e : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ Matrix J J ℂ)
    (he : ∀ i, e (Complex.I ⊗ₜ[ℝ] Z i) = Matrix.single i i 1)
    (m : J → ℤ) (v : V) (hv : v ≠ 0)
    (hd : ∀ i, ((complexifiedFiniteRepresentationLieHom hV τ hτ).comp e.symm.toLieHom)
      (Matrix.single i i 1) v = (m i : ℂ) • v)
    (hu : ∀ i j : J, i < j →
      ((complexifiedFiniteRepresentationLieHom hV τ hτ).comp e.symm.toLieHom)
        (Matrix.single i j 1) v = 0) :
    let X := fun j ↦ rootCompactGenerator (I := I) (p ∘ γ j) (by simp [h₀ j])
    HasRepresentationLevelAtMost hV (scalarCharacterTwist χ (τ.comp p)) hμ
      (fun j ↦ rootCompactGenerator (I := IU) (γ j) (h₀ j)) 2 ↔
      HasRepresentationLevelAtMost hV τ hτ X 2 ∧
        ∀ i, |2 * m i + (if positive then 1 else -1)| ≤ 4 := by
  classical
  intro X
  let D := imaginaryFiniteRepresentationDifferential hV τ hτ
  choose a ha hdet using fun j ↦ symplecticCompactDeterminant_of_normalizedRootRotation
    (l j) (r j) (hlr j) (p ∘ γ j) (c j) (hc j) (hexp j)
  have hsmall (j : R) : a j = 0 ∨ a j = 1 ∨ a j = -1 := by
    specialize ha j
    split_ifs at ha with h
    · exact Or.inr ha
    · exact Or.inl ha
  have hcoef (i : J) (j : R) (h : p ∘ γ j = β i) : a j = 1 := by
    apply exp_imaginarySlope_injective
    intro t
    rw [← hdet j t]
    change (symplecticCompactDeterminant J ((p ∘ γ j) t) : ℂ) = _
    rw [h, symplecticCompactDeterminant_coordinatePhase]
    norm_num
  have hcoef' (i : J) (j : R) (h : p ∘ γ j = fun t ↦ β i (-t)) : a j = -1 := by
    apply exp_imaginarySlope_injective
    intro t
    rw [← hdet j t]
    change (symplecticCompactDeterminant J ((p ∘ γ j) t) : ℂ) = _
    rw [h, symplecticCompactDeterminant_coordinatePhase]
    congr 1
    push_cast
    ring
  have hX (i : J) (j : R) (h : p ∘ γ j = β i) : X j = Z i := by
    dsimp only [X]
    congr 1
  have hX' (i : J) (j : R) (h : p ∘ γ j = fun t ↦ β i (-t)) : X j = -Z i := by
    rw [← rootCompactGenerator_reverse (β i) (hs i) (typeCCompactCoordinatePhase_zero i)]
    dsimp only [X]
    congr 1
  have hmEig (i : J) : (D (Z i)).HasEigenvalue (m i : ℂ) := by
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv⟩
    have h := hd i
    rw [← he i] at h
    change complexifiedFiniteRepresentationLieHom hV τ hτ
      (e.symm (e (Complex.I ⊗ₜ[ℝ] Z i))) v = _ at h
    rw [e.symm_apply_apply] at h
    exact h
  have hiff := hasRepresentationLevelAtMost_halfDeterminant_iff p hp hV τ hτ χ hχ hμ γ hγ h₀
    a hdet positive hsq 2
  constructor
  · intro hpet
    refine ⟨hasRepresentationLevelTwo_of_halfDeterminant_twist p hp hV τ hτ χ hχ hμ γ hγ
      h₀ hadd hper a hsmall hdet positive hsq hpet, ?_⟩
    intro i
    apply (norm_shifted_intCast_le_two_iff positive (m i)).mp
    obtain ⟨j, h | h⟩ := hphase i
    · have hz : (D (X j)).HasEigenvalue (m i : ℂ) := hX i j h ▸ hmEig i
      simpa only [hcoef i j h, Int.cast_one] using (hiff.mp hpet).2 j _ hz
    · have hz : (D (X j)).HasEigenvalue (-(m i : ℂ)) := by
        rw [hX' i j h]
        dsimp only [D]
        rw [imaginaryFiniteRepresentationDifferential_neg]
        exact Module.End.hasEigenvalue_neg_iff.mpr (by simpa only [neg_neg] using hmEig i)
      have hh := (hiff.mp hpet).2 j _ hz
      simpa only [hcoef' i j h, Int.cast_neg, Int.cast_one, neg_neg, norm_phase_reverse] using hh
  · rintro ⟨hl, hm⟩
    have hphaseBound (i : J) (z : ℂ) (hz : (D (Z i)).HasEigenvalue z) :
        ‖z + (if positive then 1 else -1) / 2‖ ≤ 2 := by
      obtain ⟨k, rfl⟩ := two_pi_period_imaginary_eigenvalue hV τ hτ (β i) (hs i)
        (typeCCompactCoordinatePhase_zero i) (phase_add i) (phase_period i) z hz
      have hb := typeC_phase_eigenvalue_between_highestWeight_entries hV τ hτ e he hs m v hv
        0 (Fin.last n) (fun i ↦ Fin.zero_le i) (fun i ↦ Fin.le_last i) hd hu i (k : ℂ) hz
      rw [Complex.intCast_re] at hb
      apply (norm_shifted_intCast_le_two_iff positive k).mpr
      have hmin := (abs_le.mp (hm (Fin.last n))).1
      have hmax := (abs_le.mp (hm 0)).2
      have hlow : m (Fin.last n) ≤ k := by exact_mod_cast hb.1
      have hhigh : k ≤ m 0 := by exact_mod_cast hb.2
      exact abs_le.mpr ⟨by omega, by omega⟩
    apply hiff.mpr
    refine ⟨hl.1, fun j z hz ↦ ?_⟩
    change (D (X j)).HasEigenvalue z at hz
    by_cases h : (l j).elim id id = (r j).elim id id
    · obtain hη | hη := typeC_normalizedLongRootRotation_eq_phase
        (l j) (r j) (hlr j) h (p ∘ γ j) (c j) (hc j) (hexp j)
      · have heq := funext hη
        rw [hX _ j heq] at hz
        simpa only [hcoef _ j heq, Int.cast_one] using hphaseBound _ z hz
      · have heq := funext hη
        rw [hX' _ j heq] at hz
        dsimp only [D] at hz
        rw [imaginaryFiniteRepresentationDifferential_neg] at hz
        have hh := hphaseBound _ (-z) (Module.End.hasEigenvalue_neg_iff.mp hz)
        simp only [hcoef' _ j heq, Int.cast_neg, Int.cast_one, neg_neg]
        simpa only [neg_neg] using (norm_phase_reverse positive (-z)).trans_le hh
    · have hzero : a j = 0 := by simpa only [if_neg h] using ha j
      cases positive <;> simpa [hzero] using hl.2 j z hz

end Langlands.RealCoveringGroups
