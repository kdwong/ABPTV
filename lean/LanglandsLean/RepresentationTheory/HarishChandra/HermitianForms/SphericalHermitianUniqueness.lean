import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.InvariantHermitianForms
import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.SemisimpleMultiplicity
import Mathlib.RepresentationTheory.Invariants

/-! # Uniqueness of the invariant form on a spherical module -/

noncomputable section

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L V : Type*} [Group K] [LieRing L] [LieAlgebra ℝ L]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

set_option backward.isDefEq.respectTransparency false in
/-- Two invariant Hermitian forms coincide if they agree on the spherical line.

Blueprint: unitary_shimura.spherical_hermitian_uniqueness
-/
theorem invariantHermitianForm_eq_of_spherical_normalization
    (ρ : Representation ℂ K V) (σ : L →ₗ⁅ℝ⁆ Module.End ℂ V)
    (hρ : Representation.IsSemisimpleRepresentation ρ)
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
    rw [LinearMap.mem_ker]
    ext x
    change h (v : V) x = 0
    by_contra hx
    let q : ρ.IntertwiningMap (Representation.trivial ℂ K ℂ) :=
      ⟨h (v : V), fun k ↦ LinearMap.ext (hl k)⟩
    have hq : Function.Surjective q := by
      intro z
      refine ⟨(z / h (v : V) x) • x, ?_⟩
      change h (v : V) _ = z
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hx]
    obtain ⟨a, ha⟩ := exists_intertwining_lift_of_semisimple hρ q hq
      (Representation.IntertwiningMap.id _)
    let w : ρ.invariants := ⟨a 1, fun k ↦ (a.isIntertwining _ _ k 1).symm⟩
    obtain ⟨z, hz⟩ := (finrank_eq_one_iff_of_nonzero' v hv).mp hsph w
    have h1 : h (v : V) (w : V) = 1 := ha 1
    have h0 : h (v : V) (v : V) = 0 := sub_eq_zero.mpr hvbc
    have he : z • (v : V) = (w : V) := congrArg Subtype.val hz
    rw [← he, map_smul, h0, smul_zero] at h1
    exact zero_ne_one h1
  have htop := (hirr h.ker
      (fun k x hx ↦ by
        rw [LinearMap.mem_ker] at hx ⊢
        ext y
        have hi := hK k x (ρ k⁻¹ y)
        simpa [hx] using hi)
      (fun X x hx ↦ by
        rw [LinearMap.mem_ker] at hx ⊢
        ext y
        simpa only [hx, LinearMap.zero_apply, add_zero] using hL X x y)).resolve_left
    (fun he ↦ by
      apply hv
      apply Subtype.ext
      change (v : V) = 0
      simpa only [he, Submodule.mem_bot] using hvh)
  exact sub_eq_zero.mp (LinearMap.ker_eq_top.mp htop)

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
    (hρ : Representation.IsSemisimpleRepresentation ρ)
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
