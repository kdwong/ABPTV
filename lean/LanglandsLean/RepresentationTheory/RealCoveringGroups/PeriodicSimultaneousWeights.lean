import LanglandsLean.RepresentationTheory.RealCoveringGroups.PeriodicCompactSpectrum
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.Algebra.Ring.Int.Parity

/-! # Simultaneous weights of commuting periodic rotations -/

noncomputable section

open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

variable {ι E H K V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

set_option backward.isDefEq.respectTransparency false in
private theorem commute_periodicDifferentials
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (γ η : ℝ → K) (hsγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (hsη : ContMDiff 𝓘(ℝ, ℝ) I ∞ η)
    (h0γ : γ 0 = 1) (h0η : η 0 = 1) (h : ∀ s t, Commute (γ s) (η t)) :
    Commute (finiteRepresentationDifferential hV ρ hρ (rootCompactGenerator γ h0γ))
      (finiteRepresentationDifferential hV ρ hρ (rootCompactGenerator η h0η)) := by
  let A := finiteRepresentationDifferential hV ρ hρ (rootCompactGenerator γ h0γ)
  let B := finiteRepresentationDifferential hV ρ hρ (rootCompactGenerator η h0η)
  have hA (t : ℝ) : A * ρ (η t) = ρ (η t) * A :=
    finiteRepresentationDifferential_mul_of_curve_intertwines hV ρ hρ γ γ hsγ hsγ
      h0γ h0γ (ρ (η t)) (fun s ↦ (h s t).map ρ)
  exact (finiteRepresentationDifferential_mul_of_curve_intertwines hV ρ hρ η η hsη hsη
    h0η h0η A (fun t ↦ (hA t).symm) : B * A = A * B).symm

private theorem periodWeight_halfTurn
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (γ : ℝ → K) (hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h0 : γ 0 = 1)
    (hm : ∀ s t, γ (s + t) = γ s * γ t)
    (v : V) (m : ℤ)
    (hv : finiteRepresentationDifferential hV ρ hρ (rootCompactGenerator γ h0) v =
      (-Complex.I * (m : ℂ)) • v) :
    ρ (γ Real.pi) v = ((-1 : ℂ) ^ m) • v := by
  rw [oneParameter_apply_of_eigenvector hV ρ hρ γ hs h0 hm v _ hv]
  congr 1
  rw [show -Complex.I * (m : ℂ) * (Real.pi : ℂ) = (m : ℂ) * (-(Real.pi * Complex.I)) by ring,
    Complex.exp_int_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- A family of smooth $2\pi$-periodic one-parameter subgroups whose
differentials commute spans the representation by simultaneous integral
weight spaces.

Blueprint: unitary_shimura.periodic_simultaneous_weights
-/
theorem periodic_iSup_jointIntegerWeights_eq_top
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (γ : ι → ℝ → K) (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i))
    (h0 : ∀ i, γ i 0 = 1) (hm : ∀ i s t, γ i (s + t) = γ i s * γ i t)
    (hp : ∀ i, γ i (2 * Real.pi) = 1)
    (hc : ∀ i j, Commute
      (finiteRepresentationDifferential hV ρ hρ (rootCompactGenerator (γ i) (h0 i)))
      (finiteRepresentationDifferential hV ρ hρ (rootCompactGenerator (γ j) (h0 j)))) :
    let D (i : ι) := finiteRepresentationDifferential hV ρ hρ (rootCompactGenerator (γ i) (h0 i))
    (⨆ (m : ι → ℤ), ⨅ i, (D i).eigenspace (-Complex.I * (m i : ℂ))) = ⊤ := by
  let := hV
  let D (i : ι) := finiteRepresentationDifferential hV ρ hρ (rootCompactGenerator (γ i) (h0 i))
  let U := ⨆ (m : ι → ℤ), ⨅ i, (D i).eigenspace (-Complex.I * (m i : ℂ))
  change U = ⊤
  have hd (i : ι) (z : ℂ) : (D i).maxGenEigenspace z = (D i).eigenspace z :=
    maxGenEigenspace_finiteRepresentationDifferential_eq_eigenspace_of_period
      hV ρ hρ (γ i) (hs i) (h0 i) (hm i) _ (by positivity) (hp i) z
  have hspan := Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    D (fun i j _ ↦ hc i j) (fun i ↦ Module.End.iSup_maxGenEigenspace_eq_top (D i))
  simp_rw [hd] at hspan
  apply top_unique
  rw [← hspan]
  apply iSup_le
  intro z v hv
  by_cases hv₀ : v = 0
  · rw [hv₀]
    exact U.zero_mem
  have hz (i : ι) : D i v = z i • v :=
    Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hv i)
  have hint (i : ι) : ∃ m : ℤ, z i = -Complex.I * (m : ℂ) := by
    have he : (imaginaryFiniteRepresentationDifferential hV ρ hρ
        (rootCompactGenerator (γ i) (h0 i))).HasEigenvalue (Complex.I * z i) := by
      apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
      exact ⟨Module.End.mem_eigenspace_iff.mpr (by
        rw [imaginaryFiniteRepresentationDifferential_apply]
        change Complex.I • (D i v) = _
        rw [hz, smul_smul]), hv₀⟩
    obtain ⟨m, hm'⟩ := two_pi_period_imaginary_eigenvalue hV ρ hρ
      (γ i) (hs i) (h0 i) (hm i) (hp i) _ he
    refine ⟨m, ?_⟩
    rw [← hm', ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  choose m hzm using hint
  apply le_iSup (fun m : ι → ℤ ↦ ⨅ i, (D i).eigenspace (-Complex.I * (m i : ℂ))) m
  exact (Submodule.mem_iInf _).mpr fun i ↦
    Module.End.mem_eigenspace_iff.mpr ((hz i).trans (congrArg (fun c : ℂ ↦ c • v) (hzm i)))

set_option backward.isDefEq.respectTransparency false in
/-- The simultaneous integral weight spaces are bounded by two when
each imaginary differential has spectrum bounded by two.

Blueprint: unitary_shimura.periodic_simultaneous_weights
-/
theorem periodic_iSup_jointBoundedIntegerWeights_eq_top
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (γ : ι → ℝ → K) (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i))
    (h0 : ∀ i, γ i 0 = 1) (hm : ∀ i s t, γ i (s + t) = γ i s * γ i t)
    (hp : ∀ i, γ i (2 * Real.pi) = 1) (hc : ∀ i j s t, Commute (γ i s) (γ j t))
    (hl : ∀ i z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (γ i) (h0 i))).HasEigenvalue z → ‖z‖ ≤ 2) :
    let D (i : ι) := finiteRepresentationDifferential hV ρ hρ (rootCompactGenerator (γ i) (h0 i))
    (⨆ (m : {m : ι → ℤ // ∀ i, |m i| ≤ 2}), ⨅ i, (D i).eigenspace (-Complex.I * (m.val i : ℂ))) = ⊤ := by
  let D (i : ι) := finiteRepresentationDifferential hV ρ hρ (rootCompactGenerator (γ i) (h0 i))
  let U := ⨆ (m : {m : ι → ℤ // ∀ i, |m i| ≤ 2}), ⨅ i, (D i).eigenspace (-Complex.I * (m.val i : ℂ))
  change U = ⊤
  have hspan : (⨆ m : ι → ℤ, ⨅ i, (D i).eigenspace (-Complex.I * (m i : ℂ))) = ⊤ :=
    periodic_iSup_jointIntegerWeights_eq_top hV ρ hρ γ hs h0 hm hp fun i j ↦
      commute_periodicDifferentials hV ρ hρ (γ i) (γ j) (hs i) (hs j) (h0 i) (h0 j) (hc i j)
  apply top_unique
  rw [← hspan]
  apply iSup_le
  intro m v hv
  by_cases hv₀ : v = 0
  · rw [hv₀]
    exact U.zero_mem
  have hb (i : ι) : |m i| ≤ 2 := by
    have hi := Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hv i)
    have he : (imaginaryFiniteRepresentationDifferential hV ρ hρ
        (rootCompactGenerator (γ i) (h0 i))).HasEigenvalue (m i : ℂ) := by
      refine Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv₀⟩
      change Complex.I • (D i v) = (m i : ℂ) • v
      rw [hi, smul_smul, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    have hn := hl i _ he
    rw [Complex.norm_intCast] at hn
    exact_mod_cast hn
  exact (le_iSup (fun m : {m : ι → ℤ // ∀ i, |m i| ≤ 2} ↦
    ⨅ i, (D i).eigenspace (-Complex.I * (m.val i : ℂ))) ⟨m, hb⟩) hv

/-- The imaginary generators of commuting smooth periodic rotations
have a joint decomposition into the bounded integral eigenspaces.

Blueprint: unitary_shimura.periodic_simultaneous_weights
-/
theorem periodic_iSup_jointBoundedImaginaryWeights_eq_top
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (γ : ι → ℝ → K) (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i))
    (h₀ : ∀ i, γ i 0 = 1) (hm : ∀ i s t, γ i (s + t) = γ i s * γ i t)
    (hp : ∀ i, γ i (2 * Real.pi) = 1) (hc : ∀ i j s t, Commute (γ i s) (γ j t))
    (hl : ∀ i z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (γ i) (h₀ i))).HasEigenvalue z → ‖z‖ ≤ 2) :
    (⨆ m : {m : ι → ℤ // ∀ i, |m i| ≤ 2}, ⨅ i,
      (imaginaryFiniteRepresentationDifferential hV ρ hρ
        (rootCompactGenerator (γ i) (h₀ i))).eigenspace (m.val i : ℂ)) = ⊤ := by
  have hspan := periodic_iSup_jointBoundedIntegerWeights_eq_top hV ρ hρ γ hs h₀ hm hp hc hl
  dsimp only at hspan
  apply top_unique
  rw [← hspan]
  apply iSup_mono
  intro m
  apply iInf_mono
  intro i v hv
  rw [Module.End.mem_eigenspace_iff] at hv ⊢
  change Complex.I • (finiteRepresentationDifferential hV ρ hρ
    (rootCompactGenerator (γ i) (h₀ i))) v = (m.val i : ℂ) • v
  rw [hv, smul_smul, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

/-- A bound $q\le 2$ on the imaginary differentials gives a joint
decomposition with the same integral bound $q$ on every coordinate.

Blueprint: unitary_shimura.periodic_simultaneous_weights
-/
theorem periodic_iSup_jointBoundedImaginaryWeights_eq_top_of_bound
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (γ : ι → ℝ → K) (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i))
    (h₀ : ∀ i, γ i 0 = 1) (hm : ∀ i s t, γ i (s + t) = γ i s * γ i t)
    (hp : ∀ i, γ i (2 * Real.pi) = 1) (hc : ∀ i j s t, Commute (γ i s) (γ j t))
    (q : ℤ) (hq : q ≤ 2)
    (hl : ∀ i z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (γ i) (h₀ i))).HasEigenvalue z → ‖z‖ ≤ (q : ℝ)) :
    let D (i : ι) := imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (γ i) (h₀ i))
    (⨆ m : {m : ι → ℤ // ∀ i, |m i| ≤ q}, ⨅ i,
      (D i).eigenspace (m.val i : ℂ)) = ⊤ := by
  intro D
  have hq' : (q : ℝ) ≤ 2 := by exact_mod_cast hq
  have hspan := periodic_iSup_jointBoundedImaginaryWeights_eq_top hV ρ hρ γ hs h₀ hm hp hc
    (fun i z hz ↦ (hl i z hz).trans hq')
  change (⨆ m : {m : ι → ℤ // ∀ i, |m i| ≤ 2}, ⨅ i, (D i).eigenspace (m.val i : ℂ)) = ⊤ at hspan
  apply top_unique
  rw [← hspan]
  apply iSup_le
  intro m v hv
  by_cases hv₀ : v = 0
  · rw [hv₀]
    exact Submodule.zero_mem _
  have hb (i : ι) : |m.val i| ≤ q := by
    have hi := (Submodule.mem_iInf _).mp hv i
    have hz := hl i _ (Module.End.hasEigenvalue_of_hasEigenvector ⟨hi, hv₀⟩)
    rw [Complex.norm_intCast] at hz
    exact_mod_cast hz
  exact (le_iSup (fun w : {w : ι → ℤ // ∀ i, |w i| ≤ q} ↦
    ⨅ i, (D i).eigenspace (w.val i : ℂ)) ⟨m.val, hb⟩) hv

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- The common fixed space of the half turns of commuting smooth
two-pi-periodic rotations is spanned by simultaneous weight spaces with
even integer weights. If the imaginary differentials have eigenvalues
of absolute value at most two, these weights take values in
$\{-2,0,2\}$.

Blueprint: unitary_shimura.periodic_simultaneous_weights
-/
theorem periodic_halfTurnFixed_eq_iSup_boundedEvenWeights
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (γ : ι → ℝ → K) (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i))
    (h0 : ∀ i, γ i 0 = 1)
    (hm : ∀ i s t, γ i (s + t) = γ i s * γ i t)
    (hp : ∀ i, γ i (2 * Real.pi) = 1)
    (hc : ∀ i j s t, Commute (γ i s) (γ j t))
    (hl : ∀ i z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (γ i) (h0 i))).HasEigenvalue z → ‖z‖ ≤ 2) :
    let D (i : ι) := finiteRepresentationDifferential hV ρ hρ (rootCompactGenerator (γ i) (h0 i))
    (⨅ i, Module.End.eigenspace (ρ (γ i Real.pi)) 1) =
      ⨆ (m : {m : ι → ℤ // ∀ i, m i = -2 ∨ m i = 0 ∨ m i = 2}),
        ⨅ i, (D i).eigenspace (-Complex.I * (m.val i : ℂ)) := by
  let := hV
  let D (i : ι) := finiteRepresentationDifferential hV ρ hρ (rootCompactGenerator (γ i) (h0 i))
  let S := ⨅ i, Module.End.eigenspace (ρ (γ i Real.pi)) 1
  let B := {m : ι → ℤ // ∀ i, m i = -2 ∨ m i = 0 ∨ m i = 2}
  let U := ⨆ m : B, ⨅ i, (D i).eigenspace (-Complex.I * (m.val i : ℂ))
  change S = U
  have hd (i : ι) (z : ℂ) : (D i).maxGenEigenspace z = (D i).eigenspace z :=
    maxGenEigenspace_finiteRepresentationDifferential_eq_eigenspace_of_period
      hV ρ hρ (γ i) (hs i) (h0 i) (hm i) _ (by positivity) (hp i) z
  have hcomm (i j : ι) : Commute (D i) (D j) :=
    commute_periodicDifferentials hV ρ hρ (γ i) (γ j) (hs i) (hs j) (h0 i) (h0 j) (hc i j)
  have hpres (i : ι) : Set.MapsTo (D i) S S := by
    intro v hv
    change v ∈ S at hv
    change D i v ∈ S
    apply (Submodule.mem_iInf _).mpr
    intro j
    have h := finiteRepresentationDifferential_mul_of_curve_intertwines
      hV ρ hρ (γ i) (γ i) (hs i) (hs i) (h0 i) (h0 i) (ρ (γ j Real.pi))
      (fun t ↦ (hc i j t Real.pi).map ρ)
    apply Module.End.mem_eigenspace_iff.mpr
    have hj := Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hv j)
    simp only [one_smul] at hj ⊢
    exact (congrArg (fun F : Module.End ℂ V ↦ F v) h).symm.trans (congrArg (D i) hj)
  let F (i : ι) : Module.End ℂ S := (D i).restrict (hpres i)
  have hFcomm (i j : ι) : Commute (F i) (F j) := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    exact DFunLike.congr_fun (hcomm i j).eq v.val
  have hspan := Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    F (fun i j _ ↦ hFcomm i j) (fun i ↦ Module.End.iSup_maxGenEigenspace_eq_top (F i))
  have hS : S = ⨆ z : ι → ℂ, S ⊓ ⨅ i, (D i).eigenspace (z i) := by
    have h := congrArg (Submodule.map S.subtype) hspan
    rw [Submodule.map_iSup, Submodule.map_top, Submodule.range_subtype] at h
    simp_rw [F, ← Submodule.inf_iInf_maxGenEigenspace_of_forall_mapsTo D S hpres, hd] at h
    exact h.symm
  apply le_antisymm
  · rw [hS]
    apply iSup_le
    intro z v hv
    by_cases hv0 : v = 0
    · simpa only [hv0] using U.zero_mem
    have hz (i : ι) : D i v = z i • v :=
      Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hv.2 i)
    have hfix (i : ι) : ρ (γ i Real.pi) v = v := by
      simpa only [one_smul] using Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hv.1 i)
    have hint (i : ι) : ∃ m : ℤ, z i = -Complex.I * (m : ℂ) ∧
        (m = -2 ∨ m = 0 ∨ m = 2) := by
      have he : (imaginaryFiniteRepresentationDifferential hV ρ hρ
          (rootCompactGenerator (γ i) (h0 i))).HasEigenvalue (Complex.I * z i) := by
        apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
        exact ⟨Module.End.mem_eigenspace_iff.mpr (by
          rw [imaginaryFiniteRepresentationDifferential_apply]
          change Complex.I • (D i v) = _
          rw [hz, smul_smul]), hv0⟩
      obtain ⟨m, hm'⟩ := two_pi_period_imaginary_eigenvalue hV ρ hρ
        (γ i) (hs i) (h0 i) (hm i) (hp i) _ he
      have hzi : z i = -Complex.I * (m : ℂ) := by
        rw [← hm', ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
      have hb := hl i _ he
      rw [hm', Complex.norm_intCast] at hb
      have hb' : |m| ≤ 2 := by exact_mod_cast hb
      have hπ := periodWeight_halfTurn hV ρ hρ (γ i) (hs i) (h0 i) (hm i) v m (by rw [hz, hzi])
      rw [hfix i] at hπ
      have hp' : (-1 : ℂ) ^ m = 1 := smul_left_injective ℂ hv0 (hπ.symm.trans (one_smul ℂ v).symm)
      have heven : Even m := by
        by_contra hne
        rw [neg_one_zpow_eq_ite, if_neg hne] at hp'
        norm_num at hp'
      refine ⟨m, hzi, ?_⟩
      rw [abs_le] at hb'
      obtain ⟨k, hk⟩ := heven
      omega
    choose m hzm hmb using hint
    apply le_iSup (fun m : B ↦ ⨅ i, (D i).eigenspace (-Complex.I * (m.val i : ℂ))) ⟨m, hmb⟩
    rw [Submodule.mem_iInf]
    intro i
    exact Module.End.mem_eigenspace_iff.mpr ((hz i).trans (congrArg (fun c : ℂ ↦ c • v) (hzm i)))
  · apply iSup_le
    intro m v hv
    dsimp only [S]
    rw [Submodule.mem_iInf] at hv ⊢
    intro i
    apply Module.End.mem_eigenspace_iff.mpr
    rw [periodWeight_halfTurn hV ρ hρ (γ i) (hs i) (h0 i) (hm i) v _ (Module.End.mem_eigenspace_iff.mp (hv i))]
    rcases m.property i with h | h | h <;> rw [h] <;> norm_num

omit [Module ℝ V] [IsScalarTower ℝ ℂ V] in
/-- Simultaneous eigenspaces indexed by distinct integer weight tuples are independent.

Blueprint: unitary_shimura.periodic_simultaneous_weights
-/
theorem iSupIndep_jointIntegerWeightSpaces (D : ι → Module.End ℂ V)
    {κ : Type*} (m : κ → ι → ℤ) (hm : Function.Injective m) :
    iSupIndep (fun a : κ ↦ ⨅ i, (D i).eigenspace (-Complex.I * (m a i : ℂ))) := by
  have hinj : Function.Injective (fun a i ↦ -Complex.I * (m a i : ℂ)) := by
    intro a b h
    apply hm
    funext i
    have hi := congrFun h i
    exact_mod_cast (mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero) hi)
  exact (iSupIndep.iInf (fun i ↦ (D i).eigenspace) fun i ↦ (D i).eigenspaces_iSupIndep).comp hinj

end Langlands.RealCoveringGroups
