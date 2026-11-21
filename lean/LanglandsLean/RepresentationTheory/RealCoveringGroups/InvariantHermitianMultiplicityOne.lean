import LanglandsLean.RepresentationTheory.RealCoveringGroups.HermitianQuotient
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFinite
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Uniqueness of invariant Hermitian forms from a compact type -/

noncomputable section

open Representation

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false in
private theorem exists_scalar_form_on_finite_compact_subrepresentation
    {K V U : Type*} [Group K] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [AddCommGroup U] [Module ℂ U] (ρ : Representation ℂ K V) (τ : Representation ℂ K U)
    (j : τ.IntertwiningMap ρ) (hj : j ≠ 0)
    (hm : Module.finrank ℂ (τ.IntertwiningMap ρ) = 1)
    (h : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hK : ∀ k v w, h (ρ k v) (ρ k w) = h v w)
    (h₀K : ∀ k v w, inner ℂ (ρ k v) (ρ k w) = inner ℂ v w)
    (S : Subrepresentation ρ) [FiniteDimensional ℂ S.toSubmodule] :
    ∃ a : ℂ, ∀ x : U, ∀ y : S.toSubmodule, h (j x) (y : V) = a * inner ℂ (j x) (y : V) := by
  let f : U →ₗ⋆[ℂ] StrongDual ℂ S.toSubmodule :=
    { toFun := fun x ↦ ((h (j x)).comp S.toSubmodule.subtype).toContinuousLinearMap
      map_add' := fun x y ↦ by
        ext v
        change h (j (x + y)) (v : V) = h (j x) (v : V) + h (j y) (v : V)
        rw [map_add, map_add, LinearMap.add_apply]
      map_smul' := fun c x ↦ by
        ext v
        change h (j (c • x)) (v : V) = star c * h (j x) (v : V)
        rw [map_smul, map_smulₛₗ, LinearMap.smul_apply]
        rfl }
  let T : U →ₗ[ℂ] S.toSubmodule :=
    (InnerProductSpace.toDual ℂ S.toSubmodule).symm.toLinearEquiv.toLinearMap.comp f
  have hT (x : U) (y : S.toSubmodule) : inner ℂ (T x) y = h (j x) (y : V) := by
    exact InnerProductSpace.toDual_symm_apply
  let I : τ.IntertwiningMap ρ :=
    ⟨S.toSubmodule.subtype.comp T, fun k ↦ by
      apply LinearMap.ext
      intro x
      suffices hT' : T (τ k x) = S.toRepresentation k (T x) from
        congrArg Subtype.val hT'
      apply ext_inner_right ℂ
      intro y
      have hy : ρ k (ρ k⁻¹ (y : V)) = (y : V) := by
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
      let z := S.toRepresentation k⁻¹ y
      have hz : (z : V) = ρ k⁻¹ (y : V) := rfl
      calc
        _ = h (j (τ k x)) (y : V) := hT _ _
        _ = h (j x) (z : V) := by
          rw [j.isIntertwining, hz, ← hK k (j x) (ρ k⁻¹ (y : V)), hy]
        _ = inner ℂ (T x) z := (hT _ _).symm
        _ = _ := by
          change inner ℂ ((T x : S.toSubmodule) : V) (z : V) =
            inner ℂ (ρ k ((T x : S.toSubmodule) : V)) (y : V)
          rw [hz, ← h₀K k ((T x : S.toSubmodule) : V) (ρ k⁻¹ (y : V)), hy]⟩
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' j hj).mp hm I
  have hcx (x : U) : ((T x : S.toSubmodule) : V) = c • j x :=
    (DFunLike.congr_fun hc x).symm
  refine ⟨(starRingEnd ℂ) c, fun x y ↦ ?_⟩
  rw [← hT]
  change inner ℂ ((T x : S.toSubmodule) : V) (y : V) = _
  rw [hcx, inner_smul_left]

set_option backward.isDefEq.respectTransparency false in
/-- On a jointly irreducible module with a locally finite compact action
and a compact type of multiplicity one, every invariant Hermitian form
is a real multiple of an invariant positive definite form.

Blueprint: unitary_shimura.hermitian_quotient
-/
theorem exists_real_smul_invariantHermitianForm_of_multiplicity_one
    {K L V U : Type*} [Group K] [LieRing L] [LieAlgebra ℝ L]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (ρ : Representation ℂ K V) (σ : L →ₗ⁅ℝ⁆ Module.End ℂ V)
    (hlf : IsLocallyFinite ρ)
    (hirr : ∀ S : Submodule ℂ V, (∀ k v, v ∈ S → ρ k v ∈ S) →
      (∀ X v, v ∈ S → σ X v ∈ S) → S = ⊥ ∨ S = ⊤)
    (τ : Representation ℂ K U) (j : τ.IntertwiningMap ρ) (hj : j ≠ 0)
    (hm : Module.finrank ℂ (τ.IntertwiningMap ρ) = 1)
    (h : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hinv : IsInvariantHermitianForm ρ σ h)
    (hunit : IsInvariantHermitianForm ρ σ (innerₛₗ ℂ)) :
    ∃ a : ℝ, h = (a : ℂ) • innerₛₗ ℂ := by
  obtain ⟨x, hx⟩ : ∃ x : U, j x ≠ 0 := by
    by_contra! hz
    apply hj
    ext u
    exact hz u
  let c := h (j x) (j x) / inner ℂ (j x) (j x)
  let : FiniteDimensional ℂ j.range.toSubmodule := Module.Finite.range j.toLinearMap
  have hline (y : U) (v : V) : h (j y) v = c * inner ℂ (j y) v := by
    obtain ⟨S, hv, hS⟩ := hlf v
    let : FiniteDimensional ℂ S.toSubmodule := hS
    let T := j.range ⊔ S
    let : FiniteDimensional ℂ T.toSubmodule :=
      inferInstanceAs (FiniteDimensional ℂ (j.range.toSubmodule ⊔ S.toSubmodule : Submodule ℂ V))
    obtain ⟨a, ha⟩ := exists_scalar_form_on_finite_compact_subrepresentation
      ρ τ j hj hm h hinv.2.1 hunit.2.1 T
    have haC : a = c := (eq_div_iff (inner_self_ne_zero.mpr hx)).mpr
      (ha x ⟨j x, (show j.range ≤ T from le_sup_left) ⟨x, rfl⟩⟩).symm
    simpa only [haC] using ha y ⟨v, (show S ≤ T from le_sup_right) hv⟩
  let H := h - c • innerₛₗ ℂ
  have hz : j x ∈ H.ker := by
    apply (mem_hermitian_radical_iff H (j x)).mpr
    intro v
    change h (j x) v - c * inner ℂ (j x) v = 0
    rw [hline, sub_self]
  have hHK (k : K) (v w : V) : H (ρ k v) (ρ k w) = H v w := by
    change h (ρ k v) (ρ k w) - c * (innerₛₗ ℂ) (ρ k v) (ρ k w) =
      h v w - c * (innerₛₗ ℂ) v w
    rw [hinv.2.1, hunit.2.1]
  have hHL (X : L) (v w : V) : H (σ X v) w + H v (σ X w) = 0 := by
    change (h (σ X v) w - c * (innerₛₗ ℂ) (σ X v) w) +
      (h v (σ X w) - c * (innerₛₗ ℂ) v (σ X w)) = 0
    rw [sub_add_sub_comm, ← mul_add, hinv.2.2, hunit.2.2, mul_zero, sub_self]
  have htop : H.ker = ⊤ := (hirr H.ker
      (fun k _ hv ↦ hermitian_radical_group_stable ρ H hHK k hv)
      (fun X _ hv ↦ hermitian_radical_lie_stable σ H hHL X hv)).resolve_left
    (fun he ↦ hx (by simpa only [he, Submodule.mem_bot] using hz))
  have hform : h = c • innerₛₗ ℂ := sub_eq_zero.mp (LinearMap.ker_eq_top.mp htop)
  have him : (h (j x) (j x)).im = 0 := by
    have ht := congrArg Complex.im (hinv.1.eq (j x) (j x))
    simp only [Complex.conj_im] at ht
    linarith only [ht]
  have hcim : c.im = 0 := by
    have ht := congrArg Complex.im (hline x (j x))
    have him₀ : (inner ℂ (j x) (j x)).im = 0 := inner_self_im (𝕜 := ℂ) (j x)
    have hre : 0 < (inner ℂ (j x) (j x)).re := (re_inner_self_pos (𝕜 := ℂ)).mpr hx
    rw [him, Complex.mul_im, him₀, mul_zero, zero_add] at ht
    exact (mul_eq_zero.mp ht.symm).resolve_right (ne_of_gt hre)
  have hc : (c.re : ℂ) = c := by
    apply Complex.ext
    · simp
    · simpa using hcim.symm
  exact ⟨c.re, hc.symm ▸ hform⟩

set_option backward.isDefEq.respectTransparency false in
/-- Every nonzero invariant Hermitian form on a unitarizable jointly
irreducible module with a compact type of multiplicity one is definite.

Blueprint: unitary_shimura.hermitian_quotient
-/
theorem invariantHermitianForm_definite_of_unitarizable_of_multiplicity_one
    {K L V U : Type*} [Group K] [LieRing L] [LieAlgebra ℝ L]
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    (ρ : Representation ℂ K V) (σ : L →ₗ⁅ℝ⁆ Module.End ℂ V)
    (hlf : IsLocallyFinite ρ)
    (hirr : ∀ S : Submodule ℂ V, (∀ k v, v ∈ S → ρ k v ∈ S) →
      (∀ X v, v ∈ S → σ X v ∈ S) → S = ⊥ ∨ S = ⊤)
    (τ : Representation ℂ K U) (j : τ.IntertwiningMap ρ) (hj : j ≠ 0)
    (hm : Module.finrank ℂ (τ.IntertwiningMap ρ) = 1)
    (h : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hinv : IsInvariantHermitianForm ρ σ h)
    (hUnit : IsUnitarizable ρ σ) (hn : h ≠ 0) :
    (∀ v ≠ 0, 0 < (h v v).re) ∨ (∀ v ≠ 0, (h v v).re < 0) := by
  obtain ⟨c, hK, hL⟩ := hUnit
  let : InnerProductSpace.Core ℂ V := c
  let : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore inferInstance
  have h₀ : IsInvariantHermitianForm ρ σ (innerₛₗ ℂ) :=
    ⟨⟨fun x y ↦ c.conj_inner_symm y x⟩, hK, hL⟩
  obtain ⟨a, ha⟩ := exists_real_smul_invariantHermitianForm_of_multiplicity_one
    ρ σ hlf hirr τ j hj hm h hinv h₀
  have ha₀ : a ≠ 0 := fun hz ↦ hn (by simpa only [hz, Complex.ofReal_zero, zero_smul] using ha)
  have hdiag (v : V) : (h v v).re = a * (inner ℂ v v).re := by
    rw [ha]
    change (((a : ℂ) * inner ℂ v v)).re = _
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rcases lt_or_gt_of_ne ha₀ with hneg | hpos
  · right
    intro v hv
    rw [hdiag]
    exact mul_neg_of_neg_of_pos hneg ((re_inner_self_pos (𝕜 := ℂ)).mpr hv)
  · left
    intro v hv
    rw [hdiag]
    exact mul_pos hpos ((re_inner_self_pos (𝕜 := ℂ)).mpr hv)

end Langlands.RealCoveringGroups
