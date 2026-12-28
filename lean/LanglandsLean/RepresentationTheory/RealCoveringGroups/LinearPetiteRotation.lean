import LanglandsLean.RepresentationTheory.RealCoveringGroups.LinearRankOneIntegration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PeriodicCompactSpectrum
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootElementSpectral
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.FiniteRepresentationLieDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactA2Level

/-!
# Squared infinitesimal action of a linear petite rotation

Home node: `unitary_shimura.linear_petite_rank_two`.

For an actual $2π$-periodic one-parameter subgroup with level at most
two, the weights are the five integers from minus two to two. On the
minus-one eigenspace of the quarter rotation the squared imaginary
differential is four times the identity.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

private theorem quarter_rotation_scalar (n : ℤ) (hn : |n| ≤ 2) :
    (2 : ℂ) * (n : ℂ)^2 = 3 + Complex.exp (-(n : ℂ) * Complex.I * (Real.pi : ℂ)) -
      2 * Complex.exp (-(n : ℂ) * Complex.I * ((Real.pi : ℂ) / 2)) -
      2 * Complex.exp (-(n : ℂ) * Complex.I * (-(Real.pi : ℂ) / 2)) := by
  have hp : (-(n : ℂ) * Complex.I * (Real.pi : ℂ)) =
      (-n : ℤ) * ((Real.pi : ℂ) * Complex.I) := by push_cast; ring
  have hq : (-(n : ℂ) * Complex.I * ((Real.pi : ℂ) / 2)) =
      (-n : ℤ) * ((Real.pi : ℂ) / 2 * Complex.I) := by push_cast; ring
  have hr : (-(n : ℂ) * Complex.I * (-(Real.pi : ℂ) / 2)) =
      n * ((Real.pi : ℂ) / 2 * Complex.I) := by ring
  rw [hp, hq, hr, Complex.exp_int_mul, Complex.exp_int_mul, Complex.exp_int_mul,
    Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I]
  obtain ⟨hl, hu⟩ := abs_le.mp hn
  have hc : n = -2 ∨ n = -1 ∨ n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [Complex.I_sq, Complex.inv_I, zpow_neg]

variable {E H K V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

/-- On a level-two linear compact rotation, the squared imaginary
differential on the negative eigenspace of the quarter rotation is four.

Blueprint: unitary_shimura.linear_petite_rank_two
-/
theorem imaginaryDifferential_sq_apply_of_quarterRotation_neg
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (γ : ℝ → K) (hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h0 : γ 0 = 1)
    (hmul : ∀ s t, γ (s + t) = γ s * γ t) (hperiod : γ (2 * Real.pi) = 1)
    (hlevel : ∀ z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (I := I) γ h0)).HasEigenvalue z → ‖z‖ ≤ 2) :
    let A := imaginaryFiniteRepresentationDifferential hV ρ hρ (rootCompactGenerator γ h0)
    ∀ v, ρ (γ (Real.pi / 2)) v = -v → A (A v) = (4 : ℂ) • v := by
  dsimp only
  let A := imaginaryFiniteRepresentationDifferential hV ρ hρ (rootCompactGenerator γ h0)
  let D := finiteRepresentationDifferential hV ρ hρ (rootCompactGenerator γ h0)
  let Q := ρ (γ (Real.pi / 2))
  let R := ρ (γ (-(Real.pi / 2)))
  let T := ρ (γ Real.pi)
  let L : Module.End ℂ V := (2 : ℂ) • (A * A) -
    ((3 : ℂ) • (1 : Module.End ℂ V) + T - (2 : ℂ) • Q - (2 : ℂ) • R)
  have hspan : ⨆ z : ℂ, A.eigenspace z = ⊤ := by
    rw [← top_le_iff, ← iSup_eigenspace_finiteRepresentationDifferential_eq_top_of_period
      hV ρ hρ γ hs h0 hmul (2 * Real.pi) (by positivity) hperiod]
    refine iSup_le fun b ↦ le_trans ?_ (le_iSup A.eigenspace (Complex.I * b))
    intro v hv
    apply Module.End.mem_eigenspace_iff.mpr
    change Complex.I • D v = (Complex.I * b) • v
    rw [Module.End.mem_eigenspace_iff.mp hv, smul_smul]
  have hk : (⨆ z : ℂ, A.eigenspace z) ≤ LinearMap.ker L := by
    refine iSup_le fun z v hv ↦ ?_
    by_cases hv₀ : v = 0
    · simp [hv₀]
    have hz : A.HasEigenvalue z := Module.End.hasEigenvalue_of_hasEigenvector ⟨hv, hv₀⟩
    obtain ⟨n, hn⟩ :=
      two_pi_period_imaginary_eigenvalue hV ρ hρ γ hs h0 hmul hperiod z hz
    have hb := hlevel z hz
    rw [hn, Complex.norm_intCast] at hb
    have hb' : |n| ≤ 2 := by exact_mod_cast hb
    have hAv : A v = (n : ℂ) • v := hn ▸ Module.End.mem_eigenspace_iff.mp hv
    have hDv : D v = (-(n : ℂ) * Complex.I) • v := by
      have he : Complex.I • D v = (n : ℂ) • v := hAv
      calc
        D v = (-Complex.I) • (Complex.I • D v) := by simp [smul_smul]
        _ = _ := by rw [he, smul_smul]; congr 1; ring
    have horbit (t : ℝ) : ρ (γ t) v = Complex.exp (-(n : ℂ) * Complex.I * (t : ℂ)) • v :=
      oneParameter_apply_of_eigenvector hV ρ hρ γ hs h0 hmul v _ hDv t
    rw [LinearMap.mem_ker]
    dsimp only [L]
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      Module.End.mul_apply, Module.End.one_apply, Q, R, T, horbit, hAv, map_smul,
      smul_smul, ← add_smul, ← sub_smul, Complex.ofReal_neg, Complex.ofReal_div,
      Complex.ofReal_ofNat]
    rw [← pow_two, quarter_rotation_scalar n hb', ← neg_div, sub_self, zero_smul]
  intro v hv
  have hq : Q v = -v := hv
  have hr : R v = -v := by
    have he : γ (-(Real.pi / 2)) = (γ (Real.pi / 2))⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← hmul, neg_add_cancel, h0]
    dsimp only [R]
    rw [he]
    exact representation_inverse_neg_eigenvector ρ _ v hv
  have ht : T v = v := by
    have he : T = Q * Q := by
      dsimp only [T, Q]
      rw [← map_mul, ← hmul, show Real.pi / 2 + Real.pi / 2 = Real.pi by ring]
    rw [he, Module.End.mul_apply, hq, map_neg, hq, neg_neg]
  have h : L v = 0 := hk (by simp [hspan])
  have h' : (2 : ℂ) • A (A v) = (2 : ℂ) • ((4 : ℂ) • v) := by
    rw [LinearMap.sub_apply, sub_eq_zero] at h
    change (2 : ℂ) • A (A v) =
      (3 : ℂ) • v + T v - (2 : ℂ) • Q v - (2 : ℂ) • R v at h
    rw [ht, hq, hr] at h
    rw [h]
    module
  exact (smul_right_injective V (by norm_num : (2 : ℂ) ≠ 0)) h'

attribute [local instance] LieRing.ofAssociativeRing

variable [FiniteDimensional ℝ E] [I.Boundaryless] [LieGroup I ∞ K] [T2Space K]

/-- For two periodic rotations satisfying the compact $A_2$ double-bracket
relations, a level bound of two excludes a common negative eigenvector of
their quarter rotations.

Blueprint: unitary_shimura.linear_petite_rank_two
-/
theorem eq_zero_of_compactA2_quarterRotations_neg
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (α β : ℝ → K) (hα : ContMDiff 𝓘(ℝ, ℝ) I ∞ α)
    (hβ : ContMDiff 𝓘(ℝ, ℝ) I ∞ β) (hα₀ : α 0 = 1) (hβ₀ : β 0 = 1)
    (ha : ∀ s t, α (s + t) = α s * α t) (hb : ∀ s t, β (s + t) = β s * β t)
    (hαp : α (2 * Real.pi) = 1) (hβp : β (2 * Real.pi) = 1)
    (hαl : ∀ z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator α hα₀)).HasEigenvalue z → ‖z‖ ≤ 2)
    (hβl : ∀ z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator β hβ₀)).HasEigenvalue z → ‖z‖ ≤ 2)
    (hXY : let X := rootCompactGenerator (I := I) α hα₀
           let Y := rootCompactGenerator (I := I) β hβ₀
           ⁅X, ⁅X, Y⁆⁆ = -Y ∧ ⁅Y, ⁅X, Y⁆⁆ = X)
    (v : V) (hαv : ρ (α (Real.pi / 2)) v = -v) (hβv : ρ (β (Real.pi / 2)) v = -v) :
    v = 0 := by
  let X := rootCompactGenerator (I := I) α hα₀
  let Y := rootCompactGenerator (I := I) β hβ₀
  let D := finiteRepresentationDifferential hV ρ hρ
  let A := imaginaryFiniteRepresentationDifferential hV ρ hρ X
  let B := D Y
  have haA : A = Complex.I • D X :=
    LinearMap.ext (fun w ↦ imaginaryFiniteRepresentationDifferential_apply hV ρ hρ X w)
  have hbB : imaginaryFiniteRepresentationDifferential hV ρ hρ Y = Complex.I • B :=
    LinearMap.ext (fun w ↦ imaginaryFiniteRepresentationDifferential_apply hV ρ hρ Y w)
  have hmap (U W : GroupLieAlgebra I K) : D ⁅U, W⁆ = ⁅D U, D W⁆ :=
    finiteRepresentationDifferential_map_lie hV ρ hρ U W
  have hA : ⁅A, ⁅A, B⁆⁆ = B := by
    change ⁅A, ⁅A, D Y⁆⁆ = D Y
    rw [haA, smul_lie, smul_lie, lie_smul, smul_smul, Complex.I_mul_I,
      ← hmap X Y, ← hmap X ⁅X, Y⁆, hXY.1, map_neg, neg_one_smul, neg_neg]
  have hB : ⁅B, ⁅A, B⁆⁆ = A := by
    change ⁅D Y, ⁅A, D Y⁆⁆ = A
    rw [haA, smul_lie, lie_smul, ← hmap X Y, ← hmap Y ⁅X, Y⁆, hXY.2]
  have hp : ¬ A.HasEigenvalue 3 := fun h ↦ by
    have hle := hαl 3 h
    norm_num at hle
  have hm : ¬ A.HasEigenvalue (-3) := fun h ↦ by
    have hle := hαl (-3) h
    norm_num at hle
  refine eq_zero_of_compactA2_squared_eigenvalues A B hA hB hp hm v
    (imaginaryDifferential_sq_apply_of_quarterRotation_neg hV ρ hρ α
      hα hα₀ ha hαp hαl v hαv) ?_
  have he := imaginaryDifferential_sq_apply_of_quarterRotation_neg hV ρ hρ β
    hβ hβ₀ hb hβp hβl v hβv
  change (imaginaryFiniteRepresentationDifferential hV ρ hρ Y)
    (imaginaryFiniteRepresentationDifferential hV ρ hρ Y v) = (4 : ℂ) • v at he
  rw [hbB, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, smul_smul,
    Complex.I_mul_I, neg_one_smul, neg_eq_iff_eq_neg, ← neg_smul] at he
  exact he

end Langlands.RealCoveringGroups
