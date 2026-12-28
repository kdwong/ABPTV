import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.CompactTypeLevel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PeriodicCompactSpectrum

/-!
# Highest weights and the level of a compact type

The home entry is `unitary_shimura.highest_weight_level`.
The first theorem is the highest-weight comparison for a negation-stable
set of tested directions. The second applies it to the actual imaginary
orbit differentials under the comparison of their spectra with the
weights on those directions.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

open Module

variable {X J : Type*} [AddCommGroup X] [Module ℝ X]

variable {E H K V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

set_option backward.isDefEq.respectTransparency false in
/-- An absolute spectral bound can be checked on a nonzero constituent when
the subgroup of translates preserves the endomorphism up to sign.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem spectralBound_iff_of_subrepresentation_and_signed_translates
    {L U W : Type*} [Group L] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup W] [Module ℂ W] [Nontrivial W]
    (ρ : Representation ℂ L U) [Representation.IsIrreducible ρ]
    (H M : Subgroup L) (hprod : ∀ x : L, ∃ m : M, ∃ h : H, x = (m : L) * (h : L))
    (σ : Representation ℂ H W) (j : σ.IntertwiningMap (ρ.comp H.subtype))
    (hj : Function.Injective j) (D : Module.End ℂ U) (D' : Module.End ℂ W)
    (hD : ∀ w, D (j w) = j (D' w)) (hspan : (⨆ b : ℂ, D'.eigenspace b) = ⊤)
    (hM : ∀ m : M, (∀ v, D (ρ m v) = ρ m (D v)) ∨ (∀ v, D (ρ m v) = -(ρ m (D v))))
    (c : ℝ) :
    (∀ b : ℂ, D.HasEigenvalue b → ‖b‖ ≤ c) ↔ ∀ b : ℂ, D'.HasEigenvalue b → ‖b‖ ≤ c := by
  constructor
  · intro h b hb
    obtain ⟨w, hw⟩ := hb.exists_hasEigenvector
    apply h b
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := j w)
    exact ⟨Module.End.mem_eigenspace_iff.mpr (by rw [hD, hw.apply_eq_smul, map_smul]),
      fun hz ↦ hw.2 (hj (hz.trans j.map_zero.symm))⟩
  · intro h
    let B := {b : ℂ | ‖b‖ ≤ c}
    let P : Submodule ℂ U := ⨆ b ∈ B, D.eigenspace b
    have hmap (m : M) (b : ℂ) (hb : b ∈ B) (v : U) (hv : v ∈ D.eigenspace b) :
        ρ m v ∈ P := by
      have he := Module.End.mem_eigenspace_iff.mp hv
      rcases hM m with hm | hm
      · apply (le_iSup_of_le b (le_iSup (fun _ : b ∈ B ↦ D.eigenspace b) hb) : D.eigenspace b ≤ P)
        exact Module.End.mem_eigenspace_iff.mpr (by rw [hm, he, map_smul])
      · have hneg : -b ∈ B := by simpa only [B, Set.mem_ofPred_eq, norm_neg] using hb
        apply (le_iSup_of_le (-b) (le_iSup (fun _ : -b ∈ B ↦ D.eigenspace (-b)) hneg) :
          D.eigenspace (-b) ≤ P)
        exact Module.End.mem_eigenspace_iff.mpr (by rw [hm, he, map_smul, neg_smul])
    have hcontain (m : M) (w : W) : ρ m (j w) ∈ P := by
      let f := (ρ m).comp j.toLinearMap
      have hle : (⨆ b : ℂ, D'.eigenspace b) ≤ P.comap f := by
        apply iSup_le
        intro b v hv
        change ρ m (j v) ∈ P
        by_cases hv₀ : v = 0
        · rw [hv₀, map_zero, map_zero]
          exact P.zero_mem
        · have hb : b ∈ B := h b (Module.End.hasEigenvalue_of_hasEigenvector ⟨hv, hv₀⟩)
          apply hmap m b hb
          exact Module.End.mem_eigenspace_iff.mpr (by
            rw [hD, Module.End.mem_eigenspace_iff.mp hv, map_smul])
      apply hle
      rw [hspan]
      exact Submodule.mem_top
    let A := Set.range fun p : L × W ↦ ρ p.1 (j p.2)
    let S : Subrepresentation ρ :=
      ⟨Submodule.span ℂ A, fun k v hv ↦ by
        have hs : Submodule.span ℂ A ≤ (Submodule.span ℂ A).comap (ρ k) := by
          apply Submodule.span_le.mpr
          rintro _ ⟨⟨x, w⟩, rfl⟩
          change ρ k (ρ x (j w)) ∈ Submodule.span ℂ A
          rw [← Module.End.mul_apply, ← map_mul]
          exact Submodule.subset_span ⟨(k * x, w), rfl⟩
        exact hs hv⟩
    have hS : S = ⊤ := by
      rcases eq_bot_or_eq_top S with hbot | htop
      · obtain ⟨w, hw⟩ := exists_ne (0 : W)
        have hmem : j w ∈ S.toSubmodule := by
          apply Submodule.subset_span
          exact ⟨(1, w), by change ρ 1 (j w) = j w; rw [map_one, Module.End.one_apply]⟩
        rw [hbot] at hmem
        have hz : j w = 0 := hmem
        exact (hw (hj (hz.trans j.map_zero.symm))).elim
      · exact htop
    have hle : S.toSubmodule ≤ P := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨x, w⟩, rfl⟩
      obtain ⟨m, u, rfl⟩ := hprod x
      change ρ ((m : L) * (u : L)) (j w) ∈ P
      rw [map_mul, Module.End.mul_apply]
      exact (j.isIntertwining σ (ρ.comp H.subtype) u w) ▸ hcontain m (σ u w)
    have hP : P = ⊤ := by
      apply top_unique
      rw [hS] at hle
      exact hle
    intro b hb
    by_contra hbad
    have hd : Disjoint (D.eigenspace b) P := D.eigenspaces_iSupIndep.disjoint_biSup hbad
    have hz : D.eigenspace b = ⊥ := by simpa only [hP, disjoint_top] using hd
    exact hb hz

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- The level relative to periodic rotations is detected on a nonzero
identity-component constituent when a subgroup meeting the components
conjugates the rotations up to reversal of their parameters.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem hasRepresentationLevelAtMost_iff_of_signed_component_rotations
    [IsTopologicalGroup K] [LocallyConnectedSpace K]
    (M : Subgroup K)
    (hprod : ∀ x : K, ∃ u ∈ connectedComponent (1 : K), ∃ m : M, x = u * (m : K))
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (γ : ι → ℝ → K) (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i))
    (h0 : ∀ i, γ i 0 = 1) (hmul : ∀ i s t, γ i (s + t) = γ i s * γ i t)
    (hperiod : ∀ i, γ i (4 * Real.pi) = 1)
    (hconj : ∀ (m : M) i, (∀ t, (m : K) * γ i t * (m : K)⁻¹ = γ i t) ∨
      (∀ t, (m : K) * γ i t * (m : K)⁻¹ = γ i (-t))) :
    let S := Subgroup.connectedComponentOfOne K
    let O : TopologicalSpace.Opens K := ⟨(S : Set K), isOpen_connectedComponent⟩
    let : ChartedSpace H S := inferInstanceAs (ChartedSpace H O)
    ∃ (δ : ι → ℝ → S) (hδ₀ : ∀ i, δ i 0 = 1),
      (∀ i t, (δ i t : K) = γ i t) ∧ (∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (δ i)) ∧
      ∀ {W : Type*} [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
        [Nontrivial W] (hW : Module.Finite ℂ W) (σ : Representation ℂ S W)
        (hσ : IsSmoothFiniteRepresentation (I := I) hW σ)
        (j : σ.IntertwiningMap (ρ.comp S.subtype)), Function.Injective j → ∀ c : ℝ,
        HasRepresentationLevelAtMost hV ρ hρ (fun i ↦ rootCompactGenerator (γ i) (h0 i)) c ↔
          HasRepresentationLevelAtMost hW σ hσ (fun i ↦ rootCompactGenerator (δ i) (hδ₀ i)) c := by
  dsimp only
  let S := Subgroup.connectedComponentOfOne K
  let O : TopologicalSpace.Opens K := ⟨(S : Set K), isOpen_connectedComponent⟩
  let : ChartedSpace H S := inferInstanceAs (ChartedSpace H O)
  let δ (i : ι) (t : ℝ) : S := ⟨γ i t, by
    change γ i t ∈ connectedComponent (1 : K)
    have ht : t ∈ connectedComponent (0 : ℝ) := by
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      exact Set.mem_univ _
    simpa only [h0 i] using (hs i).continuous.mapsTo_connectedComponent (0 : ℝ) ht⟩
  have hδ₀ (i : ι) : δ i 0 = 1 := Subtype.ext (h0 i)
  have hδs (i : ι) : ContMDiff 𝓘(ℝ, ℝ) I ∞ (δ i) :=
    (ContMDiff.subtypeVal_comp_iff O _).mp (hs i)
  refine ⟨δ, hδ₀, fun _ _ ↦ rfl, hδs, ?_⟩
  intro W _ _ _ _ _ hW σ hσ j hj c
  have hprod' (x : K) : ∃ m : M, ∃ u : S, x = (m : K) * (u : K) := by
    obtain ⟨u, hu, m, hx⟩ := hprod x⁻¹
    refine ⟨m⁻¹, (⟨u, hu⟩ : S)⁻¹, ?_⟩
    change x = (m : K)⁻¹ * u⁻¹
    rw [← mul_inv_rev, ← hx, inv_inv]
  have hlevel (i : ι) :=
    spectralBound_iff_of_subrepresentation_and_signed_translates ρ S M hprod' σ j hj
      (imaginaryFiniteRepresentationDifferential hV ρ hρ (rootCompactGenerator (γ i) (h0 i)))
      (imaginaryFiniteRepresentationDifferential hW σ hσ (rootCompactGenerator (δ i) (hδ₀ i)))
  have hequiv (i : ι) :
      (∀ b, (imaginaryFiniteRepresentationDifferential hV ρ hρ
        (rootCompactGenerator (γ i) (h0 i))).HasEigenvalue b → ‖b‖ ≤ c) ↔
      (∀ b, (imaginaryFiniteRepresentationDifferential hW σ hσ
        (rootCompactGenerator (δ i) (hδ₀ i))).HasEigenvalue b → ‖b‖ ≤ c) := by
    apply hlevel i _ _ _ c
    · intro w
      symm
      exact imaginaryFiniteRepresentationDifferential_intertwines_of_curves hW hV σ ρ hσ hρ
        (δ i) (γ i) (hδs i) (hs i) (hδ₀ i) (h0 i) j.toLinearMap
        (fun t v ↦ j.isIntertwining σ (ρ.comp S.subtype) (δ i t) v) w
    · let D := finiteRepresentationDifferential hW σ hσ (rootCompactGenerator (δ i) (hδ₀ i))
      let A := imaginaryFiniteRepresentationDifferential hW σ hσ (rootCompactGenerator (δ i) (hδ₀ i))
      have hspan : (⨆ b : ℂ, D.eigenspace b) = ⊤ :=
        iSup_eigenspace_finiteRepresentationDifferential_eq_top_of_period hW σ hσ (δ i)
          (hδs i) (hδ₀ i) (fun s t ↦ Subtype.ext (hmul i s t)) (4 * Real.pi)
          (by positivity) (Subtype.ext (hperiod i))
      rw [← top_le_iff, ← hspan]
      exact iSup_le fun b ↦ le_trans (fun v hv ↦ Module.End.mem_eigenspace_iff.mpr (by
        change Complex.I • D v = (Complex.I * b) • v
        rw [Module.End.mem_eigenspace_iff.mp hv, smul_smul]))
        (le_iSup A.eigenspace (Complex.I * b))
    · intro m
      have hintertwine (η : ℝ → K) (hη : ContMDiff 𝓘(ℝ, ℝ) I ∞ η) (hη₀ : η 0 = 1)
          (h : ∀ t, (m : K) * γ i t * (m : K)⁻¹ = η t) (v : V) :=
        imaginaryFiniteRepresentationDifferential_intertwines_of_curves hV hV ρ ρ hρ hρ
          (γ i) η (hs i) hη (h0 i) hη₀ (ρ m) (fun t w ↦ by
            rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
              mul_inv_eq_iff_eq_mul.mp (h t)]) v
      rcases hconj m i with h | h
      · exact Or.inl fun v ↦ (hintertwine (γ i) (hs i) (h0 i) h v).symm
      · refine Or.inr fun v ↦ ?_
        have he := hintertwine (fun t ↦ γ i (-t)) ((hs i).comp contDiff_neg.contMDiff)
          (by simpa only [neg_zero] using h0 i) h v
        rw [rootCompactGenerator_reverse (γ i) (hs i) (h0 i),
          imaginaryFiniteRepresentationDifferential_neg, LinearMap.neg_apply] at he
        simpa only [neg_neg] using (congrArg Neg.neg he).symm
  change (0 ≤ c ∧ ∀ i b, _) ↔ (0 ≤ c ∧ ∀ i b, _)
  exact and_congr_right fun _ ↦ forall_congr' hequiv

end Langlands.RealCoveringGroups
