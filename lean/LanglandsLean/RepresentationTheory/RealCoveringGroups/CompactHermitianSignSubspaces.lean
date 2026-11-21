import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.RepresentationTheory.Subrepresentation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.InvariantHermitianForms

/-! # Definite invariant subspaces of a Hermitian form -/

noncomputable section

open Representation
open scoped ComplexConjugate

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- In a finite-dimensional unitary representation, an invariant
Hermitian form with a negative diagonal value is negative definite on a
nonzero invariant subspace.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem exists_negativeDefinite_subrepresentation_of_inner_invariant
    {C V : Type*} [Group C] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ C V)
    (hρ : ∀ c v w, inner ℂ (ρ c v) (ρ c w) = inner ℂ v w)
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hb : b.IsSymm)
    (hC : ∀ c v w, b (ρ c v) (ρ c w) = b v w)
    (v : V) (hv : (b v v).re < 0) :
    ∃ S : Subrepresentation ρ, (∃ x : S.toSubmodule, x ≠ 0) ∧
      ∀ x ∈ S.toSubmodule, x ≠ 0 → (b x x).re < 0 := by
  let : CompleteSpace V := FiniteDimensional.complete ℂ V
  let f : V →ₗ⋆[ℂ] StrongDual ℂ V :=
    (LinearMap.toContinuousLinearMap : (V →ₗ[ℂ] ℂ) ≃ₗ[ℂ] StrongDual ℂ V).toLinearMap.comp b
  let A : Module.End ℂ V :=
    (InnerProductSpace.toDual ℂ V).symm.toLinearEquiv.toLinearMap.comp f
  have hA (x y : V) : inner ℂ (A x) y = b x y := InnerProductSpace.toDual_symm_apply
  have hs : A.IsSymmetric := by
    intro x y
    calc
      inner ℂ (A x) y = b x y := hA x y
      _ = conj (b y x) := (hb.eq y x).symm
      _ = inner ℂ x (A y) := by rw [← hA y x, inner_conj_symm]
  have hc (c : C) (x : V) : A (ρ c x) = ρ c (A x) := by
    apply ext_inner_right ℂ
    intro y
    let z := ρ c⁻¹ y
    have hz : ρ c z = y := by
      dsimp [z]
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    rw [hA, ← hz, hC, hρ, hA]
  let d := Module.finrank ℂ V
  let e := hs.eigenvectorBasis (rfl : Module.finrank ℂ V = d)
  let values := hs.eigenvalues (rfl : Module.finrank ℂ V = d)
  have he (i : Fin d) : A (e i) = (values i : ℂ) • e i :=
    hs.apply_eigenvectorBasis rfl i
  have hn : ∃ i, values i < 0 := by
    by_contra! hn
    have hs₀ : 0 ≤ (inner ℂ (A v) v).re := by
      rw [← e.sum_inner_mul_inner (A v) v, Complex.re_sum]
      apply Finset.sum_nonneg
      intro i _
      have hi : inner ℂ (A v) (e i) * inner ℂ (e i) v =
          (values i : ℂ) * (Complex.normSq (inner ℂ (e i) v) : ℂ) := by
        rw [hs, he, inner_smul_right, mul_assoc, ← inner_conj_symm v (e i),
          mul_comm (conj _) (inner ℂ (e i) v), Complex.mul_conj]
      rw [hi, ← Complex.ofReal_mul, Complex.ofReal_re]
      exact mul_nonneg (hn i) (Complex.normSq_nonneg _)
    rw [hA] at hs₀
    exact (not_le_of_gt hv) hs₀
  obtain ⟨i, hi⟩ := hn
  let S : Subrepresentation ρ :=
    { toSubmodule := Module.End.eigenspace A (values i : ℂ)
      apply_mem_toSubmodule := fun c x hx ↦ by
        rw [Module.End.mem_eigenspace_iff] at hx ⊢
        rw [hc, hx, map_smul] }
  have hei : e i ∈ S.toSubmodule := Module.End.mem_eigenspace_iff.mpr (he i)
  have hne : e i ≠ 0 := e.toBasis.ne_zero i
  refine ⟨S, ⟨⟨e i, hei⟩, fun h ↦ hne (congrArg Subtype.val h)⟩, ?_⟩
  intro x hx hx₀
  have hx' : A x = (values i : ℂ) • x := Module.End.mem_eigenspace_iff.mp hx
  rw [← hA, hx', inner_smul_left]
  change (conj (values i : ℂ) * inner ℂ x x).re < 0
  rw [Complex.conj_ofReal]
  rw [Complex.re_ofReal_mul]
  exact mul_neg_of_neg_of_pos hi ((re_inner_self_pos (𝕜 := ℂ)).mpr hx₀)

end Langlands.RealCoveringGroups
