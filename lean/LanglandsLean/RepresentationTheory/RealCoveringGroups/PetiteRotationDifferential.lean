import LanglandsLean.RepresentationTheory.RealCoveringGroups.PeriodicCompactSpectrum
import Mathlib.Tactic.NoncommRing
import Mathlib.RepresentationTheory.Irreducible

/-!
# Infinitesimal action of a genuine petite rotation

For a smooth one-parameter subgroup with period `4π` whose value at `2π`
acts by minus one, the level bound `2` gives the four weights `±1/2` and
`±3/2`. The action at `π/2` determines the infinitesimal action by a
polynomial identity on these four eigenspaces.

Home node: `unitary_shimura.petite_rotation_differential`.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

private theorem petite_rotation_scalar (n : ℤ) (hn : n = 1 ∨ n = -1 ∨ n = 3 ∨ n = -3) :
    ((Real.sqrt 2 : ℂ) / 2) *
        (Complex.exp (-(n : ℂ) / 2 * Complex.I * ((Real.pi : ℂ) / 2)) -
          Complex.exp (-(n : ℂ) / 2 * Complex.I * (-((Real.pi : ℂ) / 2)))) -
      (1 / 2 : ℂ) * Complex.exp (-(n : ℂ) / 2 * Complex.I * (Real.pi : ℂ)) =
      -(n : ℂ) / 2 * Complex.I := by
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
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
  have hp3 : Complex.exp (3 * (Real.pi : ℂ) / 4 * Complex.I) =
      -((Real.sqrt 2 : ℂ) / 2 * (1 - Complex.I)) := by
    rw [show 3 * (Real.pi : ℂ) / 4 * Complex.I =
      -(Real.pi : ℂ) / 4 * Complex.I + (Real.pi : ℂ) * Complex.I by ring,
      Complex.exp_add_pi_mul_I, hm]
  have hm3 : Complex.exp (-(3 * (Real.pi : ℂ)) / 4 * Complex.I) =
      -((Real.sqrt 2 : ℂ) / 2 * (1 + Complex.I)) := by
    rw [show -(3 * (Real.pi : ℂ)) / 4 * Complex.I =
      (Real.pi : ℂ) / 4 * Complex.I + -((Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_add, hp, Complex.exp_neg_pi_mul_I, mul_neg_one]
  rcases hn with rfl | rfl | rfl | rfl
  · push_cast
    rw [show -(1 : ℂ) / 2 * Complex.I * (↑Real.pi / 2) = -↑Real.pi / 4 * Complex.I by ring,
      show -(1 : ℂ) / 2 * Complex.I * (-(↑Real.pi / 2)) = ↑Real.pi / 4 * Complex.I by ring,
      show -(1 : ℂ) / 2 * Complex.I * ↑Real.pi = -↑Real.pi / 2 * Complex.I by ring,
      hm, hp, Complex.exp_neg_pi_div_two_mul_I]
    linear_combination (-Complex.I / 2) * hsq
  · push_cast
    rw [show -(-1 : ℂ) / 2 * Complex.I * (↑Real.pi / 2) = ↑Real.pi / 4 * Complex.I by ring,
      show -(-1 : ℂ) / 2 * Complex.I * (-(↑Real.pi / 2)) = -↑Real.pi / 4 * Complex.I by ring,
      show -(-1 : ℂ) / 2 * Complex.I * ↑Real.pi = ↑Real.pi / 2 * Complex.I by ring,
      hp, hm, Complex.exp_pi_div_two_mul_I]
    linear_combination (Complex.I / 2) * hsq
  · push_cast
    rw [show -(3 : ℂ) / 2 * Complex.I * (↑Real.pi / 2) = -(3 * ↑Real.pi) / 4 * Complex.I by ring,
      show -(3 : ℂ) / 2 * Complex.I * (-(↑Real.pi / 2)) = 3 * ↑Real.pi / 4 * Complex.I by ring,
      show -(3 : ℂ) / 2 * Complex.I * ↑Real.pi =
        ↑Real.pi / 2 * Complex.I + -((2 * ↑Real.pi) * Complex.I) by ring,
      hm3, hp3, Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one,
      Complex.exp_pi_div_two_mul_I]
    linear_combination (-Complex.I / 2) * hsq
  · push_cast
    rw [show -(-3 : ℂ) / 2 * Complex.I * (↑Real.pi / 2) = 3 * ↑Real.pi / 4 * Complex.I by ring,
      show -(-3 : ℂ) / 2 * Complex.I * (-(↑Real.pi / 2)) = -(3 * ↑Real.pi) / 4 * Complex.I by ring,
      show -(-3 : ℂ) / 2 * Complex.I * ↑Real.pi =
        -↑Real.pi / 2 * Complex.I + (2 * ↑Real.pi) * Complex.I by ring,
      hp3, hm3, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one,
      Complex.exp_neg_pi_div_two_mul_I]
    linear_combination (Complex.I / 2) * hsq

variable {E H K V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

/-- The represented quarter rotation determines the infinitesimal generator
of a genuine petite compact rotation.

Blueprint: unitary_shimura.petite_rotation_differential
-/
theorem genuine_petite_rotation_differential
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (γ : ℝ → K) (hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h0 : γ 0 = 1)
    (hmul : ∀ s t, γ (s + t) = γ s * γ t)
    (hperiod : γ (4 * Real.pi) = 1) (hg : ρ (γ (2 * Real.pi)) = -1)
    (hlevel : ∀ z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (I := I) γ h0)).HasEigenvalue z → ‖z‖ ≤ 2) :
    finiteRepresentationDifferential hV ρ hρ (rootCompactGenerator (I := I) γ h0) =
      ((Real.sqrt 2 : ℂ) / 2) • (ρ (γ (Real.pi / 2)) - ρ (γ (-(Real.pi / 2)))) -
        (1 / 2 : ℂ) • ρ (γ Real.pi) := by
  let D := finiteRepresentationDifferential hV ρ hρ (rootCompactGenerator (I := I) γ h0)
  let A := imaginaryFiniteRepresentationDifferential hV ρ hρ
    (rootCompactGenerator (I := I) γ h0)
  let P : Module.End ℂ V :=
    ((Real.sqrt 2 : ℂ) / 2) • (ρ (γ (Real.pi / 2)) - ρ (γ (-(Real.pi / 2)))) -
      (1 / 2 : ℂ) • ρ (γ Real.pi)
  have hspan : ⨆ b : ℂ, D.eigenspace b = ⊤ :=
    iSup_eigenspace_finiteRepresentationDifferential_eq_top_of_period hV ρ hρ γ hs h0 hmul
      (4 * Real.pi) (by positivity) hperiod
  have hker : (⨆ b : ℂ, D.eigenspace b) ≤ LinearMap.ker (D - P) := by
    refine iSup_le fun b v hv ↦ ?_
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    by_cases hv0 : v = 0
    · simp [hv0]
    have hDv : D v = b • v := Module.End.mem_eigenspace_iff.mp hv
    have hAv : A v = (Complex.I * b) • v := by
      change Complex.I • D v = _
      rw [hDv, smul_smul]
    have heig : A.HasEigenvalue (Complex.I * b) :=
      Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hAv, hv0⟩
    obtain ⟨n, hn⟩ := four_pi_period_imaginary_eigenvalue hV ρ hρ γ hs h0 hmul hperiod _ heig
    have hb : b = -(n : ℂ) / 2 * Complex.I := by
      apply mul_left_cancel₀ Complex.I_ne_zero
      linear_combination hn + ((n : ℂ) / 2) * Complex.I_mul_I
    have hnorm := hlevel _ heig
    rw [hn, norm_div, Complex.norm_intCast, Complex.norm_ofNat, div_le_iff₀
      (by norm_num : (0 : ℝ) < 2)] at hnorm
    have hbound : |n| ≤ 4 := by exact_mod_cast hnorm
    have horbit (t : ℝ) : ρ (γ t) v = Complex.exp (b * (t : ℂ)) • v :=
      oneParameter_apply_of_eigenvector hV ρ hρ γ hs h0 hmul v b hDv t
    have hodd : ¬ Even n := by
      rintro ⟨k, hk⟩
      have he : b * (↑(2 * Real.pi) : ℂ) = (-k : ℤ) * (2 * ↑Real.pi * Complex.I) := by
        rw [hb, hk]
        push_cast
        ring
      have h := horbit (2 * Real.pi)
      rw [hg, LinearMap.neg_apply, Module.End.one_apply, he, Complex.exp_int_mul_two_pi_mul_I,
        one_smul] at h
      exact (show (-1 : ℂ) ≠ 1 by norm_num)
        (smul_left_injective ℂ hv0 (by simpa only [neg_one_smul, one_smul] using h))
    have hnsmall : n = 1 ∨ n = -1 ∨ n = 3 ∨ n = -3 := by
      obtain ⟨hl, hr⟩ := abs_le.mp hbound
      rw [Int.even_iff] at hodd
      omega
    change D v = ((Real.sqrt 2 : ℂ) / 2) • (ρ (γ (Real.pi / 2)) v -
      ρ (γ (-(Real.pi / 2))) v) - (1 / 2 : ℂ) • ρ (γ Real.pi) v
    rw [hDv, horbit, horbit, horbit, ← sub_smul, smul_smul, smul_smul, ← sub_smul, hb]
    push_cast
    rw [petite_rotation_scalar n hnsmall]
  ext v
  change D v = P v
  have hv : v ∈ LinearMap.ker (D - P) := hker (by simp [hspan])
  simpa only [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] using hv

/-- Two genuine petite actions on the same space agreeing at the quarter
rotations agree on the subgroup generated by the full rotations.

Blueprint: unitary_shimura.petite_rotation_differential
-/
theorem eqOn_subgroup_closure_of_genuine_petite_quarter_rotations
    {ι : Type*} (hV : Module.Finite ℂ V) (ρ σ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hσ : IsSmoothFiniteRepresentation (I := I) hV σ)
    (γ : ι → ℝ → K) (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i))
    (h0 : ∀ i, γ i 0 = 1) (hmul : ∀ i s t, γ i (s + t) = γ i s * γ i t)
    (hperiod : ∀ i, γ i (4 * Real.pi) = 1)
    (hρg : ∀ i, ρ (γ i (2 * Real.pi)) = -1) (hσg : ∀ i, σ (γ i (2 * Real.pi)) = -1)
    (hρlevel : ∀ i z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (I := I) (γ i) (h0 i))).HasEigenvalue z → ‖z‖ ≤ 2)
    (hσlevel : ∀ i z, (imaginaryFiniteRepresentationDifferential hV σ hσ
      (rootCompactGenerator (I := I) (γ i) (h0 i))).HasEigenvalue z → ‖z‖ ≤ 2)
    (hq : ∀ i, ρ (γ i (Real.pi / 2)) = σ (γ i (Real.pi / 2))) :
    Set.EqOn ρ σ (Subgroup.closure (Set.range fun p : ι × ℝ ↦ γ p.1 p.2)) := by
  apply (show Subgroup.closure (Set.range fun p : ι × ℝ ↦ γ p.1 p.2) ≤ ρ.eqLocus σ from ?_)
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨⟨i, t⟩, rfl⟩
  change ρ (γ i t) = σ (γ i t)
  have hneg : ρ (γ i (-(Real.pi / 2))) = σ (γ i (-(Real.pi / 2))) := by
    have hi : γ i (-(Real.pi / 2)) = (γ i (Real.pi / 2))⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← hmul, neg_add_cancel, h0]
    rw [hi]
    change (ρ.toHomUnits ((γ i (Real.pi / 2))⁻¹)).val =
      (σ.toHomUnits ((γ i (Real.pi / 2))⁻¹)).val
    rw [map_inv, map_inv, show ρ.toHomUnits (γ i (Real.pi / 2)) =
      σ.toHomUnits (γ i (Real.pi / 2)) from Units.ext (hq i)]
  have hπ : ρ (γ i Real.pi) = σ (γ i Real.pi) := by
    rw [show Real.pi = Real.pi / 2 + Real.pi / 2 by ring, hmul, map_mul, map_mul, hq]
  let Z := rootCompactGenerator (I := I) (γ i) (h0 i)
  let D := finiteRepresentationDifferential hV ρ hρ Z
  have hD : D = finiteRepresentationDifferential hV σ hσ Z := by
    change finiteRepresentationDifferential hV ρ hρ Z = finiteRepresentationDifferential hV σ hσ Z
    rw [genuine_petite_rotation_differential hV ρ hρ _ (hs i) (h0 i) (hmul i)
      (hperiod i) (hρg i) (hρlevel i), genuine_petite_rotation_differential hV σ hσ _
      (hs i) (h0 i) (hmul i) (hperiod i) (hσg i) (hσlevel i), hq i, hneg, hπ]
  have hspan : ⨆ b : ℂ, D.eigenspace b = ⊤ :=
    iSup_eigenspace_finiteRepresentationDifferential_eq_top_of_period hV ρ hρ _
      (hs i) (h0 i) (hmul i) (4 * Real.pi) (by positivity) (hperiod i)
  have hker : (⨆ b : ℂ, D.eigenspace b) ≤ LinearMap.ker (ρ (γ i t) - σ (γ i t)) := by
    refine iSup_le fun b v hv ↦ ?_
    have hvρ : D v = b • v := Module.End.mem_eigenspace_iff.mp hv
    have hvσ := hvρ
    rw [hD] at hvσ
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero,
      oneParameter_apply_of_eigenvector hV ρ hρ _ (hs i) (h0 i) (hmul i) v b hvρ t,
      oneParameter_apply_of_eigenvector hV σ hσ _ (hs i) (h0 i) (hmul i) v b hvσ t]
  ext v
  have hv : v ∈ LinearMap.ker (ρ (γ i t) - σ (γ i t)) := hker (by simp [hspan])
  simpa only [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] using hv

/-- Restriction of an irreducible genuine petite action to a subgroup
containing the quarter rotations preserves irreducibility if the full
rotations generate the group.

Blueprint: unitary_shimura.petite_rotation_differential
-/
theorem isIrreducible_comp_of_genuine_petite_quarter_rotations
    {ι N : Type*} [Group N] (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    [Representation.IsIrreducible ρ] (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (γ : ι → ℝ → K) (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i))
    (h0 : ∀ i, γ i 0 = 1) (hmul : ∀ i s t, γ i (s + t) = γ i s * γ i t)
    (hperiod : ∀ i, γ i (4 * Real.pi) = 1) (hg : ∀ i, ρ (γ i (2 * Real.pi)) = -1)
    (hlevel : ∀ i z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (I := I) (γ i) (h0 i))).HasEigenvalue z → ‖z‖ ≤ 2)
    (hgen : Subgroup.closure (Set.range fun p : ι × ℝ ↦ γ p.1 p.2) = ⊤)
    (j : N →* K) (hj : ∀ i, γ i (Real.pi / 2) ∈ j.range) :
    Representation.IsIrreducible (ρ.comp j) := by
  let : Nontrivial (Subrepresentation (ρ.comp j)) :=
    ⟨⟨⊤, ⊥, fun h ↦ top_ne_bot (α := Subrepresentation ρ)
      (Subrepresentation.toSubmodule_injective
        (congrArg (fun U : Subrepresentation (ρ.comp j) ↦ U.toSubmodule) h))⟩⟩
  refine ⟨fun U ↦ ?_⟩
  let S := U.toSubmodule
  have hinv (i : ι) (t : ℝ) : γ i (-t) = (γ i t)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← hmul, neg_add_cancel, h0]
  have hrot (i : ι) (t : ℝ) : ∀ v ∈ S, ρ (γ i t) v ∈ S := by
    let D := finiteRepresentationDifferential hV ρ hρ (rootCompactGenerator (I := I) (γ i) (h0 i))
    have hD (v : V) (hv : v ∈ S) : D v ∈ S := by
      have hdiff := genuine_petite_rotation_differential hV ρ hρ _ (hs i) (h0 i) (hmul i)
        (hperiod i) (hg i) (hlevel i)
      change D = _ at hdiff
      have hπ : γ i Real.pi = γ i (Real.pi / 2) * γ i (Real.pi / 2) := by
        rw [← hmul, show Real.pi / 2 + Real.pi / 2 = Real.pi by ring]
      obtain ⟨n, hn⟩ := hj i
      rw [hdiff, hinv, hπ, ← hn, ← map_inv, ← map_mul]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply]
      exact S.sub_mem (S.smul_mem _ (S.sub_mem (U.apply_mem_toSubmodule n hv)
        (U.apply_mem_toSubmodule n⁻¹ hv))) (S.smul_mem _ (U.apply_mem_toSubmodule (n * n) hv))
    let := hV
    have hspan : ⨆ b : ℂ, D.genEigenspace b 1 = ⊤ := by
      simpa only [Module.End.eigenspace] using
        iSup_eigenspace_finiteRepresentationDifferential_eq_top_of_period hV ρ hρ _ (hs i)
          (h0 i) (hmul i) (4 * Real.pi) (by positivity) (hperiod i)
    have hsplit := Submodule.eq_iSup_inf_genEigenspace 1 hD hspan
    have hp : S ≤ S.comap (ρ (γ i t)) := by
      refine hsplit.le.trans (iSup_le fun b v hv ↦ ?_)
      have hb : D v = b • v := Module.End.mem_eigenspace_iff.mp hv.2
      change ρ (γ i t) v ∈ S
      rw [oneParameter_apply_of_eigenvector hV ρ hρ _ (hs i) (h0 i) (hmul i) v b hb]
      exact S.smul_mem _ hv.1
    exact hp
  let P : Subgroup K :=
    { carrier := {k | ∀ v ∈ S, ρ k v ∈ S ∧ ρ k⁻¹ v ∈ S}
      one_mem' := by simp
      mul_mem' := fun {k l} hk hl v hv ↦ by
        rw [mul_inv_rev, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
        exact ⟨(hk _ (hl v hv).1).1, (hl _ (hk v hv).2).2⟩
      inv_mem' := fun {k} hk v hv ↦ by
        simpa only [inv_inv] using (hk v hv).symm }
  have hP : Subgroup.closure (Set.range fun p : ι × ℝ ↦ γ p.1 p.2) ≤ P := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨⟨i, t⟩, rfl⟩ v hv
    exact ⟨hrot i t v hv, hinv i t ▸ hrot i (-t) v hv⟩
  let U' : Subrepresentation ρ :=
    ⟨S, fun k v hv ↦ (hP (hgen ▸ Subgroup.mem_top k) v hv).1⟩
  rcases eq_bot_or_eq_top U' with hb | ht
  · exact Or.inl (Subrepresentation.toSubmodule_injective
      (congrArg (fun W : Subrepresentation ρ ↦ W.toSubmodule) hb))
  · exact Or.inr (Subrepresentation.toSubmodule_injective
      (congrArg (fun W : Subrepresentation ρ ↦ W.toSubmodule) ht))

/-- For the tensor product of the pseudospherical quarter action and a Weyl
involution, the quarter-rotation expression reduces to the product of the
Cartan operator and the Weyl involution shifted by one half.

Blueprint: unitary_shimura.petite_rotation_differential
-/
theorem petite_quarter_expression_of_tensor_factors {R : Type*} [Ring R] [Algebra ℂ R]
    (a s : R) (q : Rˣ) (ha : a * a = -1) (hs : s * s = 1) (hc : Commute a s)
    (hq : (q : R) = ((Real.sqrt 2 : ℂ) / 2) • (s * (1 + a))) :
    ((Real.sqrt 2 : ℂ) / 2) • ((q : R) - (↑q⁻¹ : R)) - (1 / 2 : ℂ) • (q : R) ^ 2 =
      a * (s - (1 / 2 : ℂ) • 1) := by
  let c : ℂ := (Real.sqrt 2 : ℂ) / 2
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hc2 : c * c = 1 / 2 := by
    dsimp [c]
    linear_combination hsq / 4
  have hplus : s * (1 + a) * s = 1 + a := by
    have hcomm : Commute (1 + a) s := (Commute.one_left s).add_left hc
    rw [mul_assoc, hcomm.eq, ← mul_assoc, hs, one_mul]
  have hnorm : (1 + a) * (1 - a) = (2 : ℂ) • (1 : R) := by
    calc
      _ = 1 - a * a := by noncomm_ring
      _ = _ := by rw [ha, sub_neg_eq_add, two_smul]
  have hsqplus : (1 + a) * (1 + a) = (2 : ℂ) • a := by
    calc
      _ = 1 + (a + a) + a * a := by noncomm_ring
      _ = _ := by rw [ha, two_smul]; abel
  have hc_cancel (x : R) : (1 / 2 : ℂ) • ((2 : ℂ) • x) = x := by
    rw [smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]
  change (q : R) = c • (s * (1 + a)) at hq
  have hqinv : (↑q⁻¹ : R) = c • (s * (1 - a)) := by
    have hi : (q : R) * (c • (s * (1 - a))) = 1 := by
      rw [hq, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hc2,
        ← mul_assoc (s * (1 + a)) s, hplus, hnorm, hc_cancel]
    calc
      (↑q⁻¹ : R) = (↑q⁻¹ : R) * ((q : R) * (c • (s * (1 - a)))) := by rw [hi, mul_one]
      _ = _ := by rw [← mul_assoc, Units.inv_mul, one_mul]
  have hq2 : (q : R) ^ 2 = a := by
    rw [pow_two, hq, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hc2,
      ← mul_assoc (s * (1 + a)) s, hplus, hsqplus, hc_cancel]
  change c • ((q : R) - (↑q⁻¹ : R)) - (1 / 2 : ℂ) • (q : R) ^ 2 = _
  rw [hq2, hq, hqinv, ← smul_sub, smul_smul, hc2, ← mul_sub,
    show (1 + a) - (1 - a) = (2 : ℂ) • a by rw [two_smul]; abel,
    Algebra.mul_smul_comm, hc_cancel, mul_sub, Algebra.mul_smul_comm, mul_one, hc.eq]

end Langlands.RealCoveringGroups
