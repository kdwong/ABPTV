import LanglandsLean.RepresentationTheory.RealCoveringGroups.PeriodicCompactSpectrum
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootElementSpectral
import Mathlib.RepresentationTheory.Irreducible

/-!
# Differential and restriction of a pseudospherical rotation

The home node is `unitary_shimura.pseudospherical_rotation_differential`.
The proof uses the actual orbit differential and its diagonalizability for
periodic one-parameter subgroups. The restriction theorem assumes that the
given one-parameter subgroups generate the compact group.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

variable {E H K V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

/-- The differential of a pseudospherical rotation is the linear combination
of the two inverse endpoints with coefficients one quarter and minus one quarter.

Blueprint: unitary_shimura.pseudospherical_rotation_differential
-/
theorem pseudospherical_rotation_differential
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (γ : ℝ → K) (hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h0 : γ 0 = 1)
    (hmul : ∀ s t, γ (s + t) = γ s * γ t)
    (hperiod : γ (4 * Real.pi) = 1)
    (hlevel : ∀ z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (I := I) γ h0)).HasEigenvalue z → ‖z‖ ≤ 1 / 2) :
    finiteRepresentationDifferential hV ρ hρ (rootCompactGenerator (I := I) γ h0) =
      (1 / 4 : ℂ) • (ρ (γ Real.pi) - ρ (γ (-Real.pi))) := by
  let D := finiteRepresentationDifferential hV ρ hρ (rootCompactGenerator (I := I) γ h0)
  let A := imaginaryFiniteRepresentationDifferential hV ρ hρ
    (rootCompactGenerator (I := I) γ h0)
  let P : Module.End ℂ V := (1 / 4 : ℂ) • (ρ (γ Real.pi) - ρ (γ (-Real.pi)))
  have hspan : ⨆ z : ℂ, A.eigenspace z = ⊤ := by
    rw [← top_le_iff, ← iSup_eigenspace_finiteRepresentationDifferential_eq_top_of_period
      hV ρ hρ γ hs h0 hmul (4 * Real.pi) (by positivity) hperiod]
    refine iSup_le fun b ↦ le_trans ?_ (le_iSup A.eigenspace (Complex.I * b))
    intro v hv
    apply Module.End.mem_eigenspace_iff.mpr
    change Complex.I • D v = (Complex.I * b) • v
    rw [Module.End.mem_eigenspace_iff.mp hv, smul_smul]
  change D = P
  have hker : (⨆ z : ℂ, A.eigenspace z) ≤ LinearMap.ker (D - P) := by
    refine iSup_le fun z v hv ↦ ?_
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    by_cases hv0 : v = 0
    · simp [hv0]
    have hEig : A.HasEigenvalue z := Module.End.hasEigenvalue_of_hasEigenvector ⟨hv, hv0⟩
    obtain ⟨n, hn⟩ := four_pi_period_imaginary_eigenvalue hV ρ hρ γ hs h0 hmul hperiod z hEig
    have hb := hlevel z hEig
    rw [hn, norm_div, Complex.norm_intCast, Complex.norm_ofNat, div_le_div_iff_of_pos_right
      (by norm_num : (0 : ℝ) < 2)] at hb
    have hnabs : |n| ≤ 1 := by exact_mod_cast hb
    have hnsmall : n = -1 ∨ n = 0 ∨ n = 1 := by
      obtain ⟨hl, hr⟩ := abs_le.mp hnabs
      omega
    let b : ℂ := -Complex.I * z
    have hD : D v = b • v := by
      have he := (Module.End.mem_eigenspace_iff.mp hv : A v = z • v)
      change Complex.I • D v = z • v at he
      calc
        D v = (-Complex.I) • (Complex.I • D v) := by simp [smul_smul]
        _ = b • v := by rw [he, smul_smul]
    have hOrbit (t : ℝ) : ρ (γ t) v = Complex.exp (b * (t : ℂ)) • v :=
      oneParameter_apply_of_eigenvector hV ρ hρ γ hs h0 hmul v b hD t
    have hExp : (1 / 4 : ℂ) *
        (Complex.exp (b * (Real.pi : ℂ)) - Complex.exp (b * (-Real.pi : ℂ))) = b := by
      have hcases : b = Complex.I / 2 ∨ b = 0 ∨ b = -(Complex.I / 2) := by
        rcases hnsmall with h | h | h
        · left
          simp [b, hn, h]
          ring
        · right; left
          simp [b, hn, h]
        · right; right
          simp [b, hn, h]
          ring
      rcases hcases with h | h | h
      · rw [h, show Complex.I / 2 * (Real.pi : ℂ) = (Real.pi : ℂ) / 2 * Complex.I by ring,
          show Complex.I / 2 * -(Real.pi : ℂ) = (-(Real.pi : ℂ) / 2) * Complex.I by ring,
          Complex.exp_pi_div_two_mul_I, Complex.exp_neg_pi_div_two_mul_I]
        ring
      · simp [h]
      · rw [h, show -(Complex.I / 2) * (Real.pi : ℂ) =
            (-(Real.pi : ℂ) / 2) * Complex.I by ring,
          show -(Complex.I / 2) * -(Real.pi : ℂ) = (Real.pi : ℂ) / 2 * Complex.I by ring,
          Complex.exp_neg_pi_div_two_mul_I, Complex.exp_pi_div_two_mul_I]
        ring
    change D v = (1 / 4 : ℂ) • (ρ (γ Real.pi) v - ρ (γ (-Real.pi)) v)
    rw [hD, hOrbit, hOrbit, ← sub_smul, smul_smul, Complex.ofReal_neg, hExp]
  ext v
  have hv : v ∈ LinearMap.ker (D - P) := hker (by simp [hspan])
  simpa only [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] using hv


/-- Two smooth finite-dimensional representations with level at most one half
agree on the subgroup generated by the periodic rotations if they agree at
the endpoints of those rotations.

Blueprint: unitary_shimura.pseudospherical_rotation_differential
-/
theorem eqOn_subgroup_closure_of_pseudospherical_rotation_endpoints
    {ι : Type*} (hV : Module.Finite ℂ V) (ρ σ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hσ : IsSmoothFiniteRepresentation (I := I) hV σ)
    (γ : ι → ℝ → K)
    (hs : ∀ α, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ α)) (h0 : ∀ α, γ α 0 = 1)
    (hmul : ∀ α s t, γ α (s + t) = γ α s * γ α t)
    (hperiod : ∀ α, γ α (4 * Real.pi) = 1)
    (hρlevel : ∀ α z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (I := I) (γ α) (h0 α))).HasEigenvalue z → ‖z‖ ≤ 1 / 2)
    (hσlevel : ∀ α z, (imaginaryFiniteRepresentationDifferential hV σ hσ
      (rootCompactGenerator (I := I) (γ α) (h0 α))).HasEigenvalue z → ‖z‖ ≤ 1 / 2)
    (hends : ∀ α, ρ (γ α Real.pi) = σ (γ α Real.pi)) :
    Set.EqOn ρ σ (Subgroup.closure (Set.range fun p : ι × ℝ ↦ γ p.1 p.2)) := by
  apply (show Subgroup.closure (Set.range fun p : ι × ℝ ↦ γ p.1 p.2) ≤
    ρ.eqLocus σ from ?_)
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨⟨α, t⟩, rfl⟩
  change ρ (γ α t) = σ (γ α t)
  have hinv : γ α (-Real.pi) = (γ α Real.pi)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← hmul, neg_add_cancel, h0]
  have hneg : ρ (γ α (-Real.pi)) = σ (γ α (-Real.pi)) := by
    have he : ρ.toHomUnits (γ α Real.pi) = σ.toHomUnits (γ α Real.pi) :=
      Units.ext (hends α)
    rw [hinv]
    change (ρ.toHomUnits (γ α Real.pi)⁻¹).val = (σ.toHomUnits (γ α Real.pi)⁻¹).val
    rw [map_inv, map_inv, he]
  let Z := rootCompactGenerator (I := I) (γ α) (h0 α)
  let D := finiteRepresentationDifferential hV ρ hρ Z
  have hD : D = finiteRepresentationDifferential hV σ hσ Z := by
    change finiteRepresentationDifferential hV ρ hρ Z =
      finiteRepresentationDifferential hV σ hσ Z
    rw [pseudospherical_rotation_differential hV ρ hρ _ (hs α) (h0 α) (hmul α)
      (hperiod α) (hρlevel α), pseudospherical_rotation_differential hV σ hσ _
      (hs α) (h0 α) (hmul α) (hperiod α) (hσlevel α), hends α, hneg]
  have hspan : ⨆ b : ℂ, D.eigenspace b = ⊤ :=
    iSup_eigenspace_finiteRepresentationDifferential_eq_top_of_period hV ρ hρ _
      (hs α) (h0 α) (hmul α) (4 * Real.pi) (by positivity) (hperiod α)
  have hker : (⨆ b : ℂ, D.eigenspace b) ≤ LinearMap.ker (ρ (γ α t) - σ (γ α t)) := by
    refine iSup_le fun b x hx ↦ ?_
    have hxρ : D x = b • x := Module.End.mem_eigenspace_iff.mp hx
    have hxσ := hxρ
    rw [hD] at hxσ
    have hρt := oneParameter_apply_of_eigenvector hV ρ hρ _ (hs α) (h0 α) (hmul α) x b hxρ t
    have hσt := oneParameter_apply_of_eigenvector hV σ hσ _ (hs α) (h0 α) (hmul α) x b hxσ t
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    exact hρt.trans hσt.symm
  ext x
  have hx : x ∈ LinearMap.ker (ρ (γ α t) - σ (γ α t)) := hker (by simp [hspan])
  simpa only [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] using hx


private theorem periodic_rotation_mem_of_differential_mem
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (γ : ℝ → K) (hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h0 : γ 0 = 1)
    (hmul : ∀ s t, γ (s + t) = γ s * γ t)
    (T : ℝ) (hT : T ≠ 0) (hperiod : γ T = 1) (S : Submodule ℂ V)
    (hD : ∀ v ∈ S, finiteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (I := I) γ h0) v ∈ S) (t : ℝ) :
    ∀ v ∈ S, ρ (γ t) v ∈ S := by
  let := hV
  let D := finiteRepresentationDifferential hV ρ hρ (rootCompactGenerator (I := I) γ h0)
  have hspan : ⨆ b : ℂ, D.genEigenspace b 1 = ⊤ := by
    simpa only [Module.End.eigenspace] using
      iSup_eigenspace_finiteRepresentationDifferential_eq_top_of_period
        hV ρ hρ γ hs h0 hmul T hT hperiod
  have hsplit := Submodule.eq_iSup_inf_genEigenspace 1 hD hspan
  have hinv : S ≤ S.comap (ρ (γ t)) := by
    refine hsplit.le.trans ?_
    refine iSup_le fun b v hv ↦ ?_
    obtain ⟨hvS, hvD⟩ := hv
    have he := oneParameter_apply_of_eigenvector hV ρ hρ γ hs h0 hmul v b
      (Module.End.mem_eigenspace_iff.mp hvD) t
    change ρ (γ t) v ∈ S
    rw [he]
    exact S.smul_mem _ hvS
  exact hinv

/-- If the periodic rotations generate the compact group, every invariant
subspace for a group map whose image contains the endpoints is already
invariant under the whole representation.

Blueprint: unitary_shimura.pseudospherical_rotation_differential
-/
theorem isIrreducible_comp_of_pseudospherical_rotations
    {ι D : Type*} [Group D] (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (γ : ι → ℝ → K)
    (hs : ∀ α, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ α)) (h0 : ∀ α, γ α 0 = 1)
    (hmul : ∀ α s t, γ α (s + t) = γ α s * γ α t)
    (hperiod : ∀ α, γ α (4 * Real.pi) = 1)
    (hlevel : ∀ α z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (I := I) (γ α) (h0 α))).HasEigenvalue z → ‖z‖ ≤ 1 / 2)
    (hgen : Subgroup.closure (Set.range fun p : ι × ℝ ↦ γ p.1 p.2) = ⊤)
    (j : D →* K) (hj : ∀ α, γ α Real.pi ∈ j.range) :
    Representation.IsIrreducible (ρ.comp j) := by
  let : Nontrivial (Subrepresentation (ρ.comp j)) :=
    ⟨⟨⊤, ⊥, fun he ↦ by
      have h : (⊤ : Submodule ℂ V) = ⊥ :=
        congrArg (fun W : Subrepresentation (ρ.comp j) ↦ W.toSubmodule) he
      exact top_ne_bot (α := Subrepresentation ρ)
        (Subrepresentation.toSubmodule_injective h)⟩⟩
  refine ⟨?_⟩
  intro U
  let S := U.toSubmodule
  have hrot (α : ι) (t : ℝ) : ∀ v ∈ S, ρ (γ α t) v ∈ S := by
    apply periodic_rotation_mem_of_differential_mem hV ρ hρ (γ α) (hs α) (h0 α) (hmul α)
      (4 * Real.pi) (by positivity) (hperiod α) S ?_ t
    intro v hv
    rw [pseudospherical_rotation_differential hV ρ hρ (γ α) (hs α) (h0 α) (hmul α)
      (hperiod α) (hlevel α), LinearMap.smul_apply, LinearMap.sub_apply]
    have hinv (t : ℝ) : γ α (-t) = (γ α t)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← hmul, neg_add_cancel, h0]
    rw [hinv]
    obtain ⟨m, hm⟩ := hj α
    rw [← hm, ← map_inv]
    exact S.smul_mem _ (S.sub_mem
      (U.apply_mem_toSubmodule m hv) (U.apply_mem_toSubmodule m⁻¹ hv))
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
    rintro _ ⟨⟨α, t⟩, rfl⟩ v hv
    have hinv : γ α (-t) = (γ α t)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← hmul, neg_add_cancel, h0]
    exact ⟨hrot α t v hv, hinv ▸ hrot α (-t) v hv⟩
  let U' : Subrepresentation ρ :=
    ⟨S, fun k v hv ↦ (hP (hgen ▸ Subgroup.mem_top k) v hv).1⟩
  rcases eq_bot_or_eq_top U' with hb | ht
  · have h : U.toSubmodule = ⊥ :=
      congrArg (fun W : Subrepresentation ρ ↦ W.toSubmodule) hb
    exact Or.inl (Subrepresentation.toSubmodule_injective h)
  · have h : U.toSubmodule = ⊤ :=
      congrArg (fun W : Subrepresentation ρ ↦ W.toSubmodule) ht
    exact Or.inr (Subrepresentation.toSubmodule_injective h)

/-- Restriction to a subgroup containing the endpoints preserves
irreducibility for the specified generating rotations.

Blueprint: unitary_shimura.pseudospherical_rotation_differential
-/
theorem isIrreducible_comp_subtype_of_pseudospherical_rotations
    {ι : Type*} (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (γ : ι → ℝ → K)
    (hs : ∀ α, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ α)) (h0 : ∀ α, γ α 0 = 1)
    (hmul : ∀ α s t, γ α (s + t) = γ α s * γ α t)
    (hperiod : ∀ α, γ α (4 * Real.pi) = 1)
    (hlevel : ∀ α z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (I := I) (γ α) (h0 α))).HasEigenvalue z → ‖z‖ ≤ 1 / 2)
    (hgen : Subgroup.closure (Set.range fun p : ι × ℝ ↦ γ p.1 p.2) = ⊤)
    (M : Subgroup K) (hM : ∀ α, γ α Real.pi ∈ M) :
    Representation.IsIrreducible (ρ.comp M.subtype) :=
  isIrreducible_comp_of_pseudospherical_rotations hV ρ hρ γ hs h0 hmul hperiod hlevel hgen
    M.subtype (fun α ↦ ⟨⟨γ α Real.pi, hM α⟩, rfl⟩)


/-- The endpoint of a pseudospherical rotation has no eigenvalue minus one.

Blueprint: unitary_shimura.pseudospherical_rotation_differential
-/
theorem not_hasEigenvalue_neg_one_of_pseudospherical_rotation
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (γ : ℝ → K) (hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h0 : γ 0 = 1)
    (hmul : ∀ s t, γ (s + t) = γ s * γ t)
    (hperiod : γ (4 * Real.pi) = 1)
    (hlevel : ∀ z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (I := I) γ h0)).HasEigenvalue z → ‖z‖ ≤ 1 / 2) :
    ¬ Module.End.HasEigenvalue (ρ (γ Real.pi)) (-1 : ℂ) := by
  intro he
  obtain ⟨v, hv, hv0⟩ := he.exists_hasEigenvector
  have hvneg : ρ (γ Real.pi) v = -v := by
    simpa only [neg_one_smul] using Module.End.mem_eigenspace_iff.mp hv
  have hinv : γ (-Real.pi) = (γ Real.pi)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← hmul, neg_add_cancel, h0]
  have hvneg' : ρ (γ (-Real.pi)) v = -v := by
    rw [hinv]
    exact representation_inverse_neg_eigenvector ρ _ v hvneg
  have hD : finiteOrbitDerivative hV ρ v (rootCompactGenerator (I := I) γ h0) =
      (0 : ℂ) • v := by
    change finiteRepresentationDifferential hV ρ hρ (rootCompactGenerator (I := I) γ h0) v = _
    rw [pseudospherical_rotation_differential hV ρ hρ γ hs h0 hmul hperiod hlevel,
      LinearMap.smul_apply, LinearMap.sub_apply, hvneg, hvneg', sub_self, smul_zero, zero_smul]
  have h := oneParameter_apply_of_eigenvector hV ρ hρ γ hs h0 hmul v 0 hD Real.pi
  have hfix : ρ (γ Real.pi) v = v := by simpa using h
  have htwo : (2 : ℂ) • v = 0 := by
    simpa only [two_smul] using add_eq_zero_iff_eq_neg.mpr (hfix.symm.trans hvneg)
  exact hv0 ((smul_eq_zero.mp htwo).resolve_left (by norm_num))

end Langlands.RealCoveringGroups
