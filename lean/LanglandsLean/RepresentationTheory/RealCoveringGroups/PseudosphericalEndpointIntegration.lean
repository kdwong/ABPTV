import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalEndpointRelations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PeriodicCompactSpectrum

/-!
# Recovery of an endpoint from the prescribed infinitesimal action

The scalar orbit equation recovers the original Cartan action at parameter
pi for a curve with the prescribed differential.
-/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

variable {E H K M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K] [Group M]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

omit [Module ℝ V] [IsScalarTower ℝ ℂ V] in
private theorem end_eq_of_eq_on_quadratic_eigenvectors
    (T A B : Module.End ℂ V) (hT : T * T = -1)
    (h : ∀ (b : ℂ) (v : V), b * b = -1 → T v = b • v → A v = B v) : A = B := by
  ext v
  have hv : T (T v) = -v := congrArg (fun U : Module.End ℂ V ↦ U v) hT
  have ht (b : ℂ) (hb : b * b = -1) : T (T v + b • v) = b • (T v + b • v) := by
    rw [map_add, map_smul, hv, smul_add, smul_smul, hb, neg_one_smul, add_comm]
  have hp := h Complex.I _ Complex.I_mul_I (ht Complex.I Complex.I_mul_I)
  have hn : (-Complex.I) * (-Complex.I) = -1 := by rw [neg_mul_neg, Complex.I_mul_I]
  have hm := h (-Complex.I) _ hn (ht (-Complex.I) hn)
  have hd : (T v + Complex.I • v) - (T v + (-Complex.I) • v) =
      (2 : ℂ) • (Complex.I • v) := by
    rw [neg_smul, two_smul]
    abel
  have he : A ((2 : ℂ) • (Complex.I • v)) = B ((2 : ℂ) • (Complex.I • v)) := by
    rw [← hd, map_sub, map_sub, hp, hm]
  simp only [map_smul] at he
  exact smul_right_injective V Complex.I_ne_zero
    (smul_right_injective V (by norm_num : (2 : ℂ) ≠ 0) he)

/-- A smooth action with the prescribed endpoint differential has the
original endpoint action and level at most one half along the rotation.

Blueprint: unitary_shimura.pseudospherical_endpoint_relations
-/
theorem endpoint_eq_and_level_of_differential_eq_endpointOperator
    (hV : Module.Finite ℂ V) (μ : Representation ℂ K V)
    (hμ : IsSmoothFiniteRepresentation (I := I) hV μ)
    (γ : ℝ → K) (hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h0 : γ 0 = 1)
    (hmul : ∀ s t, γ (s + t) = γ s * γ t)
    (δ : Representation ℂ M V) (m z : M) (hz : δ z = -1)
    (hsq : m ^ 2 = 1 ∨ m ^ 2 = z)
    (hps : ¬ Module.End.HasEigenvalue (δ m) (-1 : ℂ))
    (hD : finiteRepresentationDifferential hV μ hμ (rootCompactGenerator (I := I) γ h0) =
      pseudosphericalEndpointOperator δ m) :
    μ (γ Real.pi) = δ m ∧
      ∀ q : ℂ, (imaginaryFiniteRepresentationDifferential hV μ hμ
        (rootCompactGenerator (I := I) γ h0)).HasEigenvalue q → ‖q‖ ≤ 1 / 2 := by
  let Z := rootCompactGenerator (I := I) γ h0
  let T := δ m
  change finiteRepresentationDifferential hV μ hμ Z = pseudosphericalEndpointOperator δ m at hD
  rcases pseudosphericalEndpointOperator_zero_or_half_smul δ m z hz hsq hps with
    ⟨hT, hX⟩ | ⟨hT, hX⟩
  · constructor
    · ext v
      have hd : finiteOrbitDerivative hV μ v Z = (0 : ℂ) • v := by
        change finiteRepresentationDifferential hV μ hμ Z v = (0 : ℂ) • v
        rw [hD, hX]
        simp
      simpa only [hT, zero_mul, Complex.exp_zero, one_smul, Module.End.one_apply] using
        oneParameter_apply_of_eigenvector hV μ hμ γ hs h0 hmul v 0 hd Real.pi
    · intro q hq
      obtain ⟨v, hv, hv₀⟩ := hq.exists_hasEigenvector
      have he := Module.End.mem_eigenspace_iff.mp hv
      change Complex.I • (finiteRepresentationDifferential hV μ hμ Z v) = q • v at he
      rw [hD, hX, LinearMap.zero_apply, smul_zero] at he
      have hq₀ := (smul_eq_zero.mp he.symm).resolve_right hv₀
      rw [hq₀, norm_zero]
      norm_num
  · change T * T = -1 at hT
    change pseudosphericalEndpointOperator δ m = (1 / 2 : ℂ) • T at hX
    constructor
    · apply end_eq_of_eq_on_quadratic_eigenvectors T _ _ hT
      intro b v hb hv
      have hd : finiteOrbitDerivative hV μ v Z = ((1 / 2 : ℂ) * b) • v := by
        change finiteRepresentationDifferential hV μ hμ Z v = ((1 / 2 : ℂ) * b) • v
        rw [hD, hX, LinearMap.smul_apply, hv, smul_smul]
      have he : Complex.exp (((1 / 2 : ℂ) * b) * (Real.pi : ℂ)) = b := by
        have hsq : b ^ 2 = Complex.I ^ 2 := by rw [pow_two, pow_two, hb, Complex.I_mul_I]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl | rfl
        · rw [show ((1 / 2 : ℂ) * Complex.I) * (Real.pi : ℂ) =
            (Real.pi : ℂ) / 2 * Complex.I by ring, Complex.exp_pi_div_two_mul_I]
        · rw [show ((1 / 2 : ℂ) * -Complex.I) * (Real.pi : ℂ) =
            -(Real.pi : ℂ) / 2 * Complex.I by ring, Complex.exp_neg_pi_div_two_mul_I]
      rw [oneParameter_apply_of_eigenvector hV μ hμ γ hs h0 hmul v _ hd Real.pi, he, hv]
    · intro q hq
      obtain ⟨v, hv, hv₀⟩ := hq.exists_hasEigenvector
      have he := Module.End.mem_eigenspace_iff.mp hv
      change Complex.I • (finiteRepresentationDifferential hV μ hμ Z v) = q • v at he
      rw [hD, hX, LinearMap.smul_apply] at he
      have ht := congrArg (fun w : V ↦ (-2 * Complex.I : ℂ) • w) he
      simp only [smul_smul] at ht
      have hc : (-2 * Complex.I : ℂ) * (Complex.I * (1 / 2)) = 1 := by
        rw [show (-2 * Complex.I : ℂ) * (Complex.I * (1 / 2)) =
          -(Complex.I * Complex.I) by ring, Complex.I_mul_I, neg_neg]
      rw [hc, one_smul] at ht
      have hEig : Module.End.HasEigenvalue T ((-2 * Complex.I) * q) :=
        Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr ht, hv₀⟩
      have hnorm : ‖(-2 * Complex.I) * q‖ = 1 := by
        rcases eigenvalue_eq_I_or_neg_I_of_sq_eq_neg_one T (by simpa only [pow_two] using hT)
          hEig with heq | heq <;> simp only [heq, norm_neg, Complex.norm_I]
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one] at hnorm
      linarith

/-- Signed endpoint conjugation intertwines the action along the whole
represented rotation with the indicated parameter sign.

Blueprint: unitary_shimura.pseudospherical_quarter_transport
-/
theorem mul_rotation_of_endpointOperator
    (hV : Module.Finite ℂ V) (μ : Representation ℂ K V)
    (hμ : IsSmoothFiniteRepresentation (I := I) hV μ)
    (γ : ℝ → K) (hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h0 : γ 0 = 1)
    (hmul : ∀ s t, γ (s + t) = γ s * γ t)
    (δ : Representation ℂ M V) (m n z : M) (hz : δ z = -1)
    (hsq : m ^ 2 = 1 ∨ m ^ 2 = z)
    (hps : ¬ Module.End.HasEigenvalue (δ m) (-1 : ℂ))
    (hD : finiteRepresentationDifferential hV μ hμ (rootCompactGenerator (I := I) γ h0) =
      pseudosphericalEndpointOperator δ m)
    (ε : Bool) (hconj : (MulAut.conj n) m = if ε then m else m⁻¹) (t : ℝ) :
    δ n * μ (γ t) = μ (γ (if ε then t else -t)) * δ n := by
  let D := finiteRepresentationDifferential hV μ hμ (rootCompactGenerator (I := I) γ h0)
  let S := δ n
  change D = pseudosphericalEndpointOperator δ m at hD
  have hDS : D * S = if ε then S * D else -(S * D) := by
    have h := mul_pseudosphericalEndpointOperator δ n m
    rw [hconj] at h
    rw [hD]
    cases ε
    · simp only [Bool.false_eq_true, if_false, pseudosphericalEndpointOperator_inv, neg_mul] at h ⊢
      simpa only [neg_neg] using (congrArg Neg.neg h).symm
    · simpa using h.symm
  have hAct (b : ℂ) (v : V) (hv : D v = b • v) :
      (S * μ (γ t)) v = (μ (γ (if ε then t else -t)) * S) v := by
    cases ε
    · have hw : D (S v) = (-b) • (S v) := by
        simpa only [Bool.false_eq_true, if_false, Module.End.mul_apply, LinearMap.neg_apply,
          hv, map_smul, neg_smul] using DFunLike.congr_fun hDS v
      change S (μ (γ t) v) = μ (γ (-t)) (S v)
      rw [oneParameter_apply_of_eigenvector hV μ hμ γ hs h0 hmul v b hv t, map_smul,
        oneParameter_apply_of_eigenvector hV μ hμ γ hs h0 hmul (S v) (-b) hw (-t),
        Complex.ofReal_neg, neg_mul_neg]
    · have hw : D (S v) = b • (S v) := by
        simpa [Module.End.mul_apply, hv] using DFunLike.congr_fun hDS v
      change S (μ (γ t) v) = μ (γ t) (S v)
      rw [oneParameter_apply_of_eigenvector hV μ hμ γ hs h0 hmul v b hv t, map_smul,
        oneParameter_apply_of_eigenvector hV μ hμ γ hs h0 hmul (S v) b hw t]
  rcases pseudosphericalEndpointOperator_zero_or_half_smul δ m z hz hsq hps with
    ⟨_, hX⟩ | ⟨hT, hX⟩
  · ext v
    apply hAct 0 v
    rw [hD, hX]
    simp
  · apply end_eq_of_eq_on_quadratic_eigenvectors (δ m) _ _ hT
    intro b v _ hv
    apply hAct ((1 / 2 : ℂ) * b) v
    rw [hD, hX, LinearMap.smul_apply, hv, smul_smul]

end Langlands.RealCoveringGroups
