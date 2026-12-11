import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalRotationDifferential

/-!
# Recovery of petite rank-one actions from their infinitesimal generators

The Cartan operator has square minus one and commutes with the Weyl
involution. Their joint eigenspaces give the represented quarter rotation
and the level bound without assuming a period of the integrated action.

Home node: `unitary_shimura.petite_rotation_differential`.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

private theorem le_of_quadratic_eigenvectors (T : Module.End ℂ V) (z : ℂ) (hz : z ≠ 0)
    (hT : ∀ v : V, T (T v) = (z * z) • v) {U W : Submodule ℂ V}
    (hW : ∀ v ∈ W, T v ∈ W)
    (hEig : ∀ v ∈ W, (T v = z • v ∨ T v = (-z) • v) → v ∈ U) : W ≤ U := by
  intro v hv
  have hp : T (T v + z • v) = z • (T v + z • v) := by
    rw [map_add, map_smul, hT, smul_add, smul_smul, add_comm]
  have hm : T (T v - z • v) = (-z) • (T v - z • v) := by
    rw [map_sub, map_smul, hT, smul_sub, smul_smul, neg_mul, neg_smul, neg_smul]
    abel
  have hU₁ := hEig _ (W.add_mem (hW v hv) (W.smul_mem z hv)) (Or.inl hp)
  have hU₂ := hEig _ (W.sub_mem (hW v hv) (W.smul_mem z hv)) (Or.inr hm)
  have hd := U.sub_mem hU₁ hU₂
  have he : (T v + z • v) - (T v - z • v) = (2 * z) • v := by
    rw [mul_smul, two_smul]
    abel
  rw [he] at hd
  have hne : (2 : ℂ) * z ≠ 0 := mul_ne_zero (by norm_num) hz
  simpa only [smul_smul, inv_mul_cancel₀ hne, one_smul] using U.smul_mem (2 * z)⁻¹ hd

private theorem le_of_petite_joint_eigenvectors (A S : Module.End ℂ V)
    (hA : A * A = -1) (hS : S * S = 1) (hAS : Commute A S) {U W : Submodule ℂ V}
    (hWA : ∀ v ∈ W, A v ∈ W) (hWS : ∀ v ∈ W, S v ∈ W)
    (hEig : ∀ (v : V), v ∈ W → ∀ (a s : ℂ), (a = Complex.I ∨ a = -Complex.I) →
      (s = 1 ∨ s = -1) → A v = a • v → S v = s • v → v ∈ U) : W ≤ U := by
  have hSq (v : V) : S (S v) = ((1 : ℂ) * 1) • v := by
    have h := DFunLike.congr_fun hS v
    simpa only [Module.End.mul_apply, Module.End.one_apply, mul_one, one_smul] using h
  apply le_of_quadratic_eigenvectors S 1 one_ne_zero hSq hWS
  intro v hv hSv
  have hs : ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ S v = s • v := by
    rcases hSv with h | h
    · exact ⟨1, Or.inl rfl, h⟩
    · exact ⟨-1, Or.inr rfl, h⟩
  obtain ⟨s, hs, hSv⟩ := hs
  let W' := W ⊓ S.eigenspace s
  have hv' : v ∈ W' := ⟨hv, Module.End.mem_eigenspace_iff.mpr hSv⟩
  have hWA' (w : V) (hw : w ∈ W') : A w ∈ W' := by
    refine ⟨hWA w hw.1, Module.End.mem_eigenspace_iff.mpr ?_⟩
    have h := DFunLike.congr_fun hAS.eq.symm w
    change S (A w) = A (S w) at h
    rw [h, Module.End.mem_eigenspace_iff.mp hw.2, map_smul]
  refine le_of_quadratic_eigenvectors A Complex.I Complex.I_ne_zero (fun w ↦ ?_)
    hWA' (fun w hw hAw ↦ ?_) hv'
  · have h := DFunLike.congr_fun hA w
    simpa only [Module.End.mul_apply, LinearMap.neg_apply, Module.End.one_apply,
      Complex.I_mul_I, neg_one_smul] using h
  · rcases hAw with h | h
    · exact hEig w hw.1 Complex.I s (Or.inl rfl) hs h (Module.End.mem_eigenspace_iff.mp hw.2)
    · exact hEig w hw.1 (-Complex.I) s (Or.inr rfl) hs h (Module.End.mem_eigenspace_iff.mp hw.2)

private theorem petite_joint_scalar_quarter (a s : ℂ) (ha : a = Complex.I ∨ a = -Complex.I)
    (hs : s = 1 ∨ s = -1) :
    Complex.exp (a * (s - 1 / 2) * ((Real.pi : ℂ) / 2)) =
      ((Real.sqrt 2 : ℂ) / 2) * (s * (1 + a)) := by
  have hcast : (Real.pi : ℂ) / 4 = ((Real.pi / 4 : ℝ) : ℂ) := by
    push_cast
    norm_num
  have hp : Complex.exp ((Real.pi : ℂ) / 4 * Complex.I) =
      (Real.sqrt 2 : ℂ) / 2 * (1 + Complex.I) := by
    rw [Complex.exp_mul_I, hcast, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast
    ring
  have hm : Complex.exp (-(Real.pi : ℂ) / 4 * Complex.I) =
      (Real.sqrt 2 : ℂ) / 2 * (1 - Complex.I) := by
    rw [neg_div, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, hcast,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast
    ring
  rcases ha with rfl | rfl <;> rcases hs with rfl | rfl
  · rw [show Complex.I * (1 - 1 / 2) * (↑Real.pi / 2) = ↑Real.pi / 4 * Complex.I by ring, hp]
    ring
  · rw [show Complex.I * (-1 - 1 / 2) * (↑Real.pi / 2) =
      ↑Real.pi / 4 * Complex.I + -(↑Real.pi * Complex.I) by ring,
      Complex.exp_add, hp, Complex.exp_neg_pi_mul_I]
    ring
  · rw [show -Complex.I * (1 - 1 / 2) * (↑Real.pi / 2) = -↑Real.pi / 4 * Complex.I by ring, hm]
    ring
  · rw [show -Complex.I * (-1 - 1 / 2) * (↑Real.pi / 2) =
      -↑Real.pi / 4 * Complex.I + ↑Real.pi * Complex.I by ring,
      Complex.exp_add_pi_mul_I, hm]
    ring

private theorem petite_joint_scalar_norm (a s : ℂ) (ha : a = Complex.I ∨ a = -Complex.I)
    (hs : s = 1 ∨ s = -1) : ‖Complex.I * (a * (s - 1 / 2))‖ ≤ 2 := by
  have h : ‖a‖ = 1 := by rcases ha with rfl | rfl <;> simp [Complex.norm_I]
  rw [norm_mul, norm_mul, Complex.norm_I, h, one_mul, one_mul]
  rcases hs with rfl | rfl
  · rw [show (1 : ℂ) - 1 / 2 = (1 : ℂ) / 2 by ring, norm_div, norm_one, Complex.norm_ofNat]
    norm_num
  · rw [show (-1 : ℂ) - 1 / 2 = -((3 : ℂ) / 2) by ring,
      norm_neg, norm_div, Complex.norm_ofNat, Complex.norm_ofNat]
    norm_num

variable {E H K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [Module ℝ V] [IsScalarTower ℝ ℂ V]

/-- A smooth action with the prescribed tensor infinitesimal generator has
the prescribed quarter action and level at most two.

Blueprint: unitary_shimura.petite_rotation_differential
-/
theorem petite_quarter_and_level_of_differential_eq
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (γ : ℝ → K) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h0 : γ 0 = 1)
    (hmul : ∀ s t, γ (s + t) = γ s * γ t)
    (A S : Module.End ℂ V) (hA : A * A = -1) (hS : S * S = 1) (hAS : Commute A S)
    (hD : finiteRepresentationDifferential hV ρ hρ (rootCompactGenerator (I := I) γ h0) =
      A * (S - (1 / 2 : ℂ) • 1)) :
    ρ (γ (Real.pi / 2)) = ((Real.sqrt 2 : ℂ) / 2) • (S * (1 + A)) ∧
      ∀ q : ℂ, (imaginaryFiniteRepresentationDifferential hV ρ hρ
        (rootCompactGenerator (I := I) γ h0)).HasEigenvalue q → ‖q‖ ≤ 2 := by
  let D := finiteRepresentationDifferential hV ρ hρ (rootCompactGenerator (I := I) γ h0)
  let Q : Module.End ℂ V := ((Real.sqrt 2 : ℂ) / 2) • (S * (1 + A))
  change D = A * (S - (1 / 2 : ℂ) • 1) at hD
  have hEig (v : V) (a s : ℂ) (ha : A v = a • v) (hs : S v = s • v) :
      D v = (a * (s - 1 / 2)) • v := by
    rw [hD, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
      hs, ← sub_smul, map_smul, ha, smul_smul, mul_comm (s - 1 / 2)]
  constructor
  · have hker : (⊤ : Submodule ℂ V) ≤ LinearMap.ker (ρ (γ (Real.pi / 2)) - Q) := by
      refine le_of_petite_joint_eigenvectors A S hA hS hAS (fun _ _ ↦ Submodule.mem_top)
        (fun _ _ ↦ Submodule.mem_top) (fun v _ a s ha hs hAv hSv ↦ ?_)
      have hqv : Q v = (((Real.sqrt 2 : ℂ) / 2) * (s * (1 + a))) • v := by
        change ((Real.sqrt 2 : ℂ) / 2) • S (v + A v) = _
        rw [hAv, show v + a • v = (1 + a) • v by rw [add_smul, one_smul], map_smul, hSv,
          smul_smul, smul_smul, mul_assoc, mul_comm (1 + a)]
      rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero,
        oneParameter_apply_of_eigenvector hV ρ hρ γ hγ h0 hmul v _ (hEig v a s hAv hSv), hqv]
      push_cast
      rw [petite_joint_scalar_quarter a s ha hs]
    ext v
    change ρ (γ (Real.pi / 2)) v = Q v
    have hv := hker (show v ∈ (⊤ : Submodule ℂ V) from Submodule.mem_top)
    simpa only [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] using hv
  · intro q hq
    by_contra! hlarge
    let W := (Complex.I • D).eigenspace q
    have hW : W ≠ ⊥ := Module.End.hasEigenvalue_iff.mp hq
    have hCommA : Commute A (Complex.I • D) := by
      rw [hD]
      exact ((Commute.refl A).mul_right (hAS.sub_right ((Commute.one_right A).smul_right _))).smul_right _
    have hCommS : Commute S (Complex.I • D) := by
      rw [hD]
      exact (hAS.symm.mul_right ((Commute.refl S).sub_right
        ((Commute.one_right S).smul_right _))).smul_right _
    have hStable (T : Module.End ℂ V) (hT : Commute T (Complex.I • D)) (v : V) (hv : v ∈ W) :
        T v ∈ W := by
      apply Module.End.mem_eigenspace_iff.mpr
      have hc := DFunLike.congr_fun hT.eq.symm v
      change (Complex.I • D) (T v) = T ((Complex.I • D) v) at hc
      rw [hc, Module.End.mem_eigenspace_iff.mp hv, map_smul]
    apply hW
    apply le_antisymm _ bot_le
    refine le_of_petite_joint_eigenvectors A S hA hS hAS (hStable A hCommA) (hStable S hCommS) ?_
    intro v hv a s ha hs hAv hSv
    by_contra! hv₀
    have hv₁ : v ≠ 0 := by simpa only [Submodule.mem_bot] using hv₀
    have hqv : (Complex.I • D) v = q • v := Module.End.mem_eigenspace_iff.mp hv
    rw [LinearMap.smul_apply, hEig v a s hAv hSv, smul_smul] at hqv
    have he := smul_left_injective ℂ hv₁ hqv
    exact (not_le_of_gt hlarge) (he ▸ petite_joint_scalar_norm a s ha hs)

/-- For a level-one-half action on a metaplectic root rotation, the quarter
rotation is the normalized sum of the identity and the endpoint action.

Blueprint: unitary_shimura.petite_rotation_differential
-/
theorem pseudospherical_differential_and_quarter_of_sq_eq_neg_one
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (γ : ℝ → K) (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h0 : γ 0 = 1)
    (hmul : ∀ s t, γ (s + t) = γ s * γ t) (hperiod : γ (4 * Real.pi) = 1)
    (hlevel : ∀ q : ℂ, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (I := I) γ h0)).HasEigenvalue q → ‖q‖ ≤ 1 / 2)
    (hA : ρ (γ Real.pi) * ρ (γ Real.pi) = -1) :
    finiteRepresentationDifferential hV ρ hρ (rootCompactGenerator (I := I) γ h0) =
        (1 / 2 : ℂ) • ρ (γ Real.pi) ∧
      ρ (γ (Real.pi / 2)) = ((Real.sqrt 2 : ℂ) / 2) • (1 + ρ (γ Real.pi)) := by
  let A := ρ (γ Real.pi)
  have hA' : A * A = -1 := hA
  have hL : ρ (γ (-Real.pi)) * A = 1 := by
    change ρ (γ (-Real.pi)) * ρ (γ Real.pi) = 1
    rw [← map_mul, ← hmul, neg_add_cancel, h0, map_one]
  have hInv : ρ (γ (-Real.pi)) = -A := by
    calc
      _ = ρ (γ (-Real.pi)) * (A * -A) := by rw [mul_neg, hA', neg_neg, mul_one]
      _ = -A := by rw [← mul_assoc, hL, one_mul]
  have hD : finiteRepresentationDifferential hV ρ hρ (rootCompactGenerator (I := I) γ h0) =
      (1 / 2 : ℂ) • A := by
    rw [pseudospherical_rotation_differential hV ρ hρ γ hγ h0 hmul hperiod hlevel, hInv]
    change (1 / 4 : ℂ) • (A - -A) = _
    module
  have h := (petite_quarter_and_level_of_differential_eq hV ρ hρ γ hγ h0 hmul A 1 hA'
    (one_mul _) (Commute.one_right A) (by
      rw [hD, mul_sub, mul_one, Algebra.mul_smul_comm, mul_one]
      module)).1
  exact ⟨hD, by simpa only [one_mul] using h⟩

end Langlands.RealCoveringGroups
