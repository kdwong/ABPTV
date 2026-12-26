import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneAbsoluteWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PeriodicCompactSpectrum
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneForbiddenWeights

/-!
# Rotation weights and quarter rotations on petite multiplicities

The home entry is `unitary_shimura.petite_simple_intertwiner`.
All weight spaces and Cartan-equivariant maps are the existing ones.
The quarter action is the conjugation action of Definition 10.5.
-/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

/-!
## Comparison of compact rotation weights with the original differential

The home entry is `unitary_shimura.normalized_rank_one_scalars`.
The generator and the imaginary differential are the existing actual orbit
differentials. A character of weight `k` has imaginary differential eigenvalue
`-k`; the sum of the opposite eigenspaces is independent of that sign convention.
-/

section

variable {E H K V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

set_option backward.isDefEq.respectTransparency false in
/-- The actual character space is the eigenspace of the original imaginary differential.

Blueprint: unitary_shimura.normalized_rank_one_scalars
-/
theorem rotationWeightSpace_eq_eigenspace
    (hV : Module.Finite ℂ V) (μ : Representation ℂ K V)
    (hμ : IsSmoothFiniteRepresentation (I := I) hV μ)
    (r : ℝ → K) (hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ r) (h0 : r 0 = 1)
    (hadd : ∀ s t, r (s + t) = r s * r t) (k : ℝ) :
    rotationWeightSpace μ r k =
      (imaginaryFiniteRepresentationDifferential hV μ hμ
        (rootCompactGenerator (I := I) r h0)).eigenspace (-(k : ℂ)) := by
  let X := rootCompactGenerator (I := I) r h0
  ext v
  rw [mem_rotationWeightSpace, Module.End.mem_eigenspace_iff]
  constructor
  · intro hv
    let := hV
    let e := (Module.finBasis ℂ V).equivFun
    have hd := orbit_hasDerivAt_zero hV μ hμ e r hs h0 v
    have hf : (fun t : ℝ ↦ e (μ (r t) v)) =
        fun t : ℝ ↦ Complex.exp (((k * t : ℝ) : ℂ) * Complex.I) • e v := by
      funext t
      rw [hv, map_smul]
    rw [hf] at hd
    have he := (((hasDerivAt_id (0 : ℝ)).const_mul k).ofReal_comp.mul_const Complex.I).cexp
    have he' : HasDerivAt
        (fun t : ℝ ↦ Complex.exp (((k * t : ℝ) : ℂ) * Complex.I))
        ((k : ℂ) * Complex.I) 0 := by
      simpa using he
    have hunique := hd.unique (he'.smul_const (e v))
    have hder : finiteOrbitDerivative hV μ v X = ((k : ℂ) * Complex.I) • v := by
      apply e.injective
      rw [map_smul]
      exact hunique
    rw [imaginaryFiniteRepresentationDifferential_apply, hder, smul_smul]
    rw [show Complex.I * ((k : ℂ) * Complex.I) = -(k : ℂ) by
      calc
        _ = (k : ℂ) * (Complex.I * Complex.I) := by ring
        _ = _ := by simp]
  · intro hv
    have he : Complex.I • finiteOrbitDerivative hV μ v X = -(k : ℂ) • v := hv
    have hder : finiteOrbitDerivative hV μ v X = ((k : ℂ) * Complex.I) • v := by
      calc
        finiteOrbitDerivative hV μ v X =
            (-Complex.I) • (Complex.I • finiteOrbitDerivative hV μ v X) := by
              simp [smul_smul]
        _ = ((k : ℂ) * Complex.I) • v := by
          rw [he, smul_smul]
          congr 1
          ring
    intro t
    have h := oneParameter_apply_of_eigenvector hV μ hμ r hs h0 hadd v
      ((k : ℂ) * Complex.I) hder t
    rw [show (k : ℂ) * Complex.I * (t : ℂ) =
      (((k * t : ℝ) : ℂ) * Complex.I) by push_cast; ring] at h
    exact h

end

variable {K V W : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]

/-- Endpoint-compatible weights of absolute value at most two are exactly the
possible contributing petite weights.

Blueprint: unitary_shimura.petite_simple_intertwiner
-/
theorem petite_compatible_rotation_weights {κ k : ℝ} (hκ : κ = 0 ∨ κ = 1 / 2)
    (hk : |k| ≤ 2)
    (hc : (∃ n : ℤ, k = κ + 2 * (n : ℝ)) ∨
      (∃ n : ℤ, k = -κ + 2 * (n : ℝ))) :
    (κ = 0 ∧ (k = 0 ∨ k = 2 ∨ k = -2)) ∨
      (κ = 1 / 2 ∧ (k = 1 / 2 ∨ k = -(1 / 2) ∨ k = 3 / 2 ∨ k = -(3 / 2))) := by
  obtain ⟨hl, hu⟩ := abs_le.mp hk
  rcases hκ with rfl | rfl
  · left
    refine ⟨rfl, ?_⟩
    rcases hc with ⟨n, hn⟩ | ⟨n, hn⟩ <;>
      have hb : (-1 : ℤ) ≤ n ∧ n ≤ 1 := by
        constructor
        · exact_mod_cast (show (-1 : ℝ) ≤ n by linarith)
        · exact_mod_cast (show (n : ℝ) ≤ 1 by linarith)
    all_goals
      obtain ⟨hnl, hnu⟩ := hb
      interval_cases n <;> norm_num at hn <;> tauto
  · right
    refine ⟨rfl, ?_⟩
    rcases hc with ⟨n, hn⟩ | ⟨n, hn⟩
    · have hnl : (-1 : ℤ) ≤ n := by
        have : (-2 : ℝ) < n := by linarith
        have : (-2 : ℤ) < n := by exact_mod_cast this
        omega
      have hnu : n ≤ (0 : ℤ) := by
        have : (n : ℝ) < 1 := by linarith
        have : n < (1 : ℤ) := by exact_mod_cast this
        omega
      interval_cases n <;> norm_num at hn <;> tauto
    · have hnl : (0 : ℤ) ≤ n := by
        have : (-1 : ℝ) < n := by linarith
        have : (-1 : ℤ) < n := by exact_mod_cast this
        omega
      have hnu : n ≤ (1 : ℤ) := by
        have : (n : ℝ) < 2 := by linarith
        have : n < (2 : ℤ) := by exact_mod_cast this
        omega
      interval_cases n <;> norm_num at hn <;> tauto

/-- Reversing the minimal inducing weight exchanges the two summands.
This is a theorem about the existing character decomposition. -/
theorem rotation_weight_decomposition_neg (r : ℝ → K) (μ₀ : Representation ℂ K W)
    (κ : ℝ)
    (hw : ∀ w : W, ∃ w₁ w₂ : W, w = w₁ + w₂ ∧
      (∀ t : ℝ, μ₀ (r t) w₁ =
        Complex.exp (((κ * t : ℝ) : ℂ) * Complex.I) • w₁) ∧
      ∀ t : ℝ, μ₀ (r t) w₂ =
        Complex.exp (((-κ * t : ℝ) : ℂ) * Complex.I) • w₂) :
    ∀ w : W, ∃ w₁ w₂ : W, w = w₁ + w₂ ∧
      (∀ t : ℝ, μ₀ (r t) w₁ =
        Complex.exp (((-κ * t : ℝ) : ℂ) * Complex.I) • w₁) ∧
      ∀ t : ℝ, μ₀ (r t) w₂ =
        Complex.exp (((-(-κ) * t : ℝ) : ℂ) * Complex.I) • w₂ := by
  intro w
  obtain ⟨w₁, w₂, he, h₁, h₂⟩ := hw w
  exact ⟨w₂, w₁, he.trans (add_comm _ _), h₂, by simpa using h₁⟩

/-- The quarter conjugation action on a source character differs from its
compatible minimal target character by the sign prescribed in (13.17)(a).

Blueprint: unitary_shimura.petite_simple_intertwiner
-/
theorem quarter_conjugation_rotation_weight
    (C : Subgroup K) (r : ℝ → K) (hπ : r Real.pi ∈ C)
    (μ : Representation ℂ K V) (μ₀ : Representation ℂ K W) {κ : ℝ}
    (hκ : κ = 0 ∨ κ = 1 / 2 ∨ κ = -(1 / 2))
    (hweights : ∀ w : W, ∃ w₁ w₂ : W, w = w₁ + w₂ ∧
      (∀ t : ℝ, μ₀ (r t) w₁ =
        Complex.exp (((κ * t : ℝ) : ℂ) * Complex.I) • w₁) ∧
      ∀ t : ℝ, μ₀ (r t) w₂ =
        Complex.exp (((-κ * t : ℝ) : ℂ) * Complex.I) • w₂)
    (n : ℤ)
    (φ : Representation.IntertwiningMap (μ.comp C.subtype) (μ₀.comp C.subtype))
    (v : V) (hv : v ∈ rotationWeightSpace μ r (κ + 2 * (n : ℝ))) :
    μ₀ (r (Real.pi / 2)) (φ (μ (r (-(Real.pi / 2))) v)) =
      (-1 : ℂ) ^ n • φ v := by
  have hsource := (mem_rotationWeightSpace μ r _ v).mp hv
  have htarget := intertwiner_rotation_weight_of_endpoint C r hπ μ μ₀ hκ hweights
    φ n v hsource
  rw [hsource, map_smul, map_smul, htarget, smul_smul, ← Complex.exp_add]
  have he : (((((κ + 2 * (n : ℝ)) * -(Real.pi / 2)) : ℝ) : ℂ) * Complex.I) +
      ((((κ * (Real.pi / 2)) : ℝ) : ℂ) * Complex.I) =
        (n : ℂ) * (-(Real.pi : ℂ) * Complex.I) := by push_cast; ring
  rw [he, Complex.exp_int_mul, show -(Real.pi : ℂ) * Complex.I =
    -((Real.pi : ℂ) * Complex.I) by ring, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

section Smooth

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace K] [ChartedSpace H K]
  [Module ℝ V] [IsScalarTower ℝ ℂ V]

/-- The actual character spaces of a periodic smooth representation span its carrier.

Blueprint: unitary_shimura.petite_simple_intertwiner
-/
theorem iSup_rotationWeightSpace_eq_top
    (hV : Module.Finite ℂ V) (μ : Representation ℂ K V)
    (hμ : IsSmoothFiniteRepresentation (I := I) hV μ)
    (r : ℝ → K) (hr : ContMDiff 𝓘(ℝ, ℝ) I ∞ r) (h0 : r 0 = 1)
    (hadd : ∀ s t, r (s + t) = r s * r t) (h4 : r (4 * Real.pi) = 1) :
    ⨆ k : ℝ, rotationWeightSpace μ r k = ⊤ := by
  let D := finiteRepresentationDifferential hV μ hμ (rootCompactGenerator (I := I) r h0)
  have hspan := iSup_eigenspace_finiteRepresentationDifferential_eq_top_of_period
    hV μ hμ r hr h0 hadd (4 * Real.pi) (by positivity) h4
  apply top_unique
  rw [← hspan]
  refine iSup_le fun b v hv ↦ ?_
  by_cases hv0 : v = 0
  · simp [hv0]
  have hD : D v = b • v := Module.End.mem_eigenspace_iff.mp hv
  have hA : (imaginaryFiniteRepresentationDifferential hV μ hμ
      (rootCompactGenerator (I := I) r h0)).HasEigenvalue (Complex.I * b) := by
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv0⟩
    change Complex.I • D v = _
    rw [hD, smul_smul]
  obtain ⟨n, hn⟩ := four_pi_period_imaginary_eigenvalue hV μ hμ r hr h0 hadd h4 _ hA
  have hb : b = -(n : ℂ) / 2 * Complex.I := by
    apply mul_left_cancel₀ Complex.I_ne_zero
    linear_combination hn + ((n : ℂ) / 2) * Complex.I_mul_I
  apply (le_iSup (fun k : ℝ ↦ rotationWeightSpace μ r k) (-(n : ℝ) / 2))
  apply (mem_rotationWeightSpace μ r _ v).mpr
  intro t
  rw [oneParameter_apply_of_eigenvector hV μ hμ r hr h0 hadd v b hD t, hb]
  congr 2
  push_cast
  ring

/-- The petite bound applies to every nonzero character vector.

Blueprint: unitary_shimura.petite_simple_intertwiner
-/
theorem abs_rotation_weight_le_of_level
    (hV : Module.Finite ℂ V) (μ : Representation ℂ K V)
    (hμ : IsSmoothFiniteRepresentation (I := I) hV μ)
    (r : ℝ → K) (hr : ContMDiff 𝓘(ℝ, ℝ) I ∞ r) (h0 : r 0 = 1)
    (hadd : ∀ s t, r (s + t) = r s * r t)
    (hlevel : ∀ z, (imaginaryFiniteRepresentationDifferential hV μ hμ
      (rootCompactGenerator (I := I) r h0)).HasEigenvalue z → ‖z‖ ≤ 2)
    (k : ℝ) (v : V) (hv : v ∈ rotationWeightSpace μ r k) (hv0 : v ≠ 0) :
    |k| ≤ 2 := by
  rw [rotationWeightSpace_eq_eigenspace hV μ hμ r hr h0 hadd] at hv
  have he := hlevel _ (Module.End.hasEigenvalue_of_hasEigenvector ⟨hv, hv0⟩)
  simpa only [norm_neg, Complex.norm_real, Real.norm_eq_abs] using he

end Smooth

end Langlands.RealCoveringGroups
