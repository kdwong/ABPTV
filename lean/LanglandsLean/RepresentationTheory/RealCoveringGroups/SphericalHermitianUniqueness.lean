import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactFiniteOrbitAveraging
import LanglandsLean.RepresentationTheory.RealCoveringGroups.HermitianQuotient

/-! # Uniqueness of the invariant form on a spherical module -/

noncomputable section

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E H K L V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
  [ChartedSpace H K] [LieRing L] [LieAlgebra ℝ L]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

set_option backward.isDefEq.respectTransparency false in
/-- Two invariant Hermitian forms coincide if they agree on the spherical line.

Blueprint: unitary_shimura.spherical_hermitian_uniqueness
-/
theorem invariantHermitianForm_eq_of_spherical_normalization
    (ρ : Representation ℂ K V) (σ : L →ₗ⁅ℝ⁆ Module.End ℂ V)
    (hρ : IsSmoothLocallyFinite (I := I) ρ)
    (hirr : ∀ S : Submodule ℂ V, (∀ k v, v ∈ S → ρ k v ∈ S) →
      (∀ X v, v ∈ S → σ X v ∈ S) → S = ⊥ ∨ S = ⊤)
    (hsph : Module.finrank ℂ ρ.invariants = 1)
    (v : ρ.invariants) (hv : v ≠ 0)
    (b c : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hb : IsInvariantHermitianForm ρ σ b) (hc : IsInvariantHermitianForm ρ σ c)
    (hvbc : b (v : V) (v : V) = c (v : V) (v : V)) :
    b = c := by
  let h := b - c
  have hK (k : K) (x y : V) : h (ρ k x) (ρ k y) = h x y := by
    change b (ρ k x) (ρ k y) - c (ρ k x) (ρ k y) = b x y - c x y
    rw [hb.2.1, hc.2.1]
  have hL (X : L) (x y : V) : h (σ X x) y + h x (σ X y) = 0 := by
    change (b (σ X x) y - c (σ X x) y) + (b x (σ X y) - c x (σ X y)) = 0
    rw [sub_add_sub_comm, hb.2.2, hc.2.2, sub_zero]
  have hl (k : K) (x : V) : h (v : V) (ρ k x) = h (v : V) x := by
    simpa only [v.property k] using hK k (v : V) x
  have hvh : (v : V) ∈ h.ker := by
    apply (mem_hermitian_radical_iff h (v : V)).mpr
    intro x
    obtain ⟨a, ha⟩ := exists_compact_fixed_mean_preserving_invariant_functionals ρ hρ x
    obtain ⟨z, hz⟩ := (finrank_eq_one_iff_of_nonzero' v hv).mp hsph a
    have hzV : z • (v : V) = (a : V) := congrArg Subtype.val hz
    have hvh' : h (v : V) (v : V) = 0 := sub_eq_zero.mpr hvbc
    rw [← ha (h (v : V)) hl, ← hzV, map_smul, hvh', smul_zero]
  have htop := (hirr h.ker
      (fun k _ hx ↦ hermitian_radical_group_stable ρ h hK k hx)
      (fun X _ hx ↦ hermitian_radical_lie_stable σ h hL X hx)).resolve_left
    (fun he ↦ by
      apply hv
      apply Subtype.ext
      change (v : V) = 0
      simpa only [he, Submodule.mem_bot] using hvh)
  exact sub_eq_zero.mp (LinearMap.ker_eq_top.mp htop)

set_option backward.isDefEq.respectTransparency false in
/-- An endomorphism fixing the spherical vector and intertwining the two actions with themselves up to conjugation preserves the invariant form.

Blueprint: unitary_shimura.spherical_hermitian_uniqueness
-/
theorem sphericalHermitianForm_invariant_of_fixed_vector
    (ρ : Representation ℂ K V) (σ : L →ₗ⁅ℝ⁆ Module.End ℂ V)
    (hρ : IsSmoothLocallyFinite (I := I) ρ)
    (hirr : ∀ S : Submodule ℂ V, (∀ k v, v ∈ S → ρ k v ∈ S) →
      (∀ X v, v ∈ S → σ X v ∈ S) → S = ⊥ ∨ S = ⊤)
    (hsph : Module.finrank ℂ ρ.invariants = 1)
    (v : ρ.invariants) (hv : v ≠ 0)
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hb : IsInvariantHermitianForm ρ σ b)
    (T : V →ₗ[ℂ] V) (hTv : T (v : V) = (v : V))
    (hTK : ∀ k, ∃ k', ∀ x, T (ρ k x) = ρ k' (T x))
    (hTL : ∀ X, ∃ X', ∀ x, T (σ X x) = σ X' (T x)) :
    ∀ x y, b (T x) (T y) = b x y := by
  let c := (b.compl₂ T).comp T
  have he (x y : V) : c x y = b (T x) (T y) := rfl
  have hc : IsInvariantHermitianForm ρ σ c := by
    refine ⟨⟨fun x y ↦ hb.1.eq (T x) (T y)⟩, ?_, ?_⟩
    · intro k x y
      obtain ⟨k', hk'⟩ := hTK k
      rw [he, he, hk', hk', hb.2.1]
    · intro X x y
      obtain ⟨X', hX'⟩ := hTL X
      rw [he, he, hX', hX', hb.2.2]
  have hbc : c = b := invariantHermitianForm_eq_of_spherical_normalization ρ σ hρ hirr hsph
    v hv c b hc hb (by rw [he, hTv])
  intro x y
  rw [← he, hbc]

set_option backward.isDefEq.respectTransparency false in
/-- A restricted invariant form on a spherical simple module is invariant
under the full compact action when the subgroup is normal and the full
group fixes the spherical vector and transports the real Lie action.

Blueprint: unitary_shimura.spherical_hermitian_uniqueness
-/
theorem isInvariantHermitianForm_of_normal_spherical_restriction
    {G : Type*} [Group G] (P : Subgroup G) [P.Normal]
    [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P] [CompactSpace P]
    [ChartedSpace H P]
    (ρ : Representation ℂ G V) (σ : L →ₗ⁅ℝ⁆ Module.End ℂ V)
    (adj : G → L → L)
    (hcov : ∀ k X v, ρ k (σ X v) = σ (adj k X) (ρ k v))
    (hρ : IsSmoothLocallyFinite (I := I) (ρ.comp P.subtype))
    (hirr : ∀ S : Submodule ℂ V, (∀ (k : P) v, v ∈ S → ρ k v ∈ S) →
      (∀ X v, v ∈ S → σ X v ∈ S) → S = ⊥ ∨ S = ⊤)
    (hsph : Module.finrank ℂ (Representation.invariants (ρ.comp P.subtype)) = 1)
    (v : Representation.invariants ρ) (hv : v ≠ 0)
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hb : IsInvariantHermitianForm (ρ.comp P.subtype) σ b) :
    IsInvariantHermitianForm ρ σ b := by
  let F := Representation.invariants (ρ.comp P.subtype)
  let w : F :=
    ⟨v.val, fun k ↦ v.property k.val⟩
  have hw : w ≠ 0 := fun he ↦ hv (Subtype.ext (congrArg (fun y : F ↦ y.val) he))
  refine ⟨hb.1, fun k ↦ ?_, hb.2.2⟩
  apply sphericalHermitianForm_invariant_of_fixed_vector (I := I) (ρ.comp P.subtype) σ hρ hirr
    hsph w hw b hb (ρ k) (v.property k)
  · intro h
    let h' : P := ⟨k * (h : G) * k⁻¹,
      (inferInstance : P.Normal).conj_mem h h.property k⟩
    refine ⟨h', fun x ↦ ?_⟩
    change (ρ k * ρ (h : G)) x = (ρ (k * (h : G) * k⁻¹) * ρ k) x
    rw [← map_mul, ← map_mul, inv_mul_cancel_right]
  · exact fun X ↦ ⟨adj k X, hcov k X⟩

omit [Module ℝ V] [IsScalarTower ℝ ℂ V] in
private theorem hermitian_diagonal_im_eq_zero
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hb : b.IsSymm) (v : V) :
    (b v v).im = 0 := by
  have h := congrArg Complex.im (hb.eq v v)
  change (star (b v v)).im = (b v v).im at h
  rw [Complex.star_def, Complex.conj_im] at h
  linarith

set_option backward.isDefEq.respectTransparency false in
/-- A normalized invariant form on a unitarizable irreducible spherical
module is positive definite.

Blueprint: unitary_shimura.spherical_hermitian_uniqueness
-/
theorem sphericalHermitianForm_pos_def_of_isUnitarizable
    (ρ : Representation ℂ K V) (σ : L →ₗ⁅ℝ⁆ Module.End ℂ V)
    (hρ : IsSmoothLocallyFinite (I := I) ρ)
    (hirr : ∀ S : Submodule ℂ V, (∀ k v, v ∈ S → ρ k v ∈ S) →
      (∀ X v, v ∈ S → σ X v ∈ S) → S = ⊥ ∨ S = ⊤)
    (hsph : Module.finrank ℂ ρ.invariants = 1)
    (v : ρ.invariants) (hv : v ≠ 0)
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hb : IsInvariantHermitianForm ρ σ b)
    (hpos : 0 < (b (v : V) (v : V)).re)
    (hu : IsUnitarizable ρ σ) :
    ∀ x : V, x ≠ 0 → 0 < (b x x).re := by
  obtain ⟨c, hc, hcp⟩ := (isUnitarizable_iff ρ σ).mp hu
  have hcv : 0 < (c (v : V) (v : V)).re :=
    hcp v (fun h ↦ hv (Subtype.ext h))
  let r := (b (v : V) (v : V)).re / (c (v : V) (v : V)).re
  have hr : 0 < r := div_pos hpos hcv
  let C := (r : ℂ) • c
  have hC (x y : V) : C x y = (r : ℂ) * c x y := rfl
  have hCi : IsInvariantHermitianForm ρ σ C := by
    refine ⟨⟨fun x y ↦ ?_⟩, fun k x y ↦ ?_, fun X x y ↦ ?_⟩
    · change star (C x y) = C y x
      rw [hC, hC, Complex.star_def, map_mul, Complex.conj_ofReal]
      exact congrArg ((r : ℂ) * ·) (hc.1.eq x y)
    · rw [hC, hC, hc.2.1]
    · rw [hC, hC, ← mul_add, hc.2.2, mul_zero]
  have hRe (x : V) : (C x x).re = r * (c x x).re := by
    rw [hC, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hval : b (v : V) (v : V) = C (v : V) (v : V) := by
    apply Complex.ext
    · rw [hRe, div_mul_cancel₀ _ hcv.ne']
    · rw [hermitian_diagonal_im_eq_zero b hb.1, hermitian_diagonal_im_eq_zero C hCi.1]
  have he := invariantHermitianForm_eq_of_spherical_normalization ρ σ hρ hirr hsph
    v hv b C hb hCi hval
  intro x hx
  rw [he, hRe]
  exact mul_pos hr (hcp x hx)

end Langlands.RealCoveringGroups
