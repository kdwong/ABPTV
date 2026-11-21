import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeATriangularOrthogonalIntersection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorCompactOrbit
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringSubgroups
import Mathlib.RepresentationTheory.Basic
import Mathlib.Topology.Covering.Basic

/-! # Determinant-one reversals of disjoint coordinate planes -/

noncomputable section

open scoped BigOperators

namespace Langlands.RealCoveringGroups

variable {J : Type*} [Fintype J] [DecidableEq J] {r : ℕ}

/-- In even dimension a prescribed set of sign reversals is realized by
diagonal signs of determinant one when its total sign is one. -/
theorem exists_even_detOne_plane_reversals (e : (Fin r ⊕ Fin r) ≃ J)
    (s : Fin r → ℤˣ) (hs : ∏ i, s i = 1) :
    ∃ d : determinantOneDiagonalSigns J,
      ∀ i, d.val (e (.inl i)) = 1 ∧ d.val (e (.inr i)) = s i := by
  let a : Fin r ⊕ Fin r → ℤˣ := Sum.elim (fun _ ↦ 1) s
  let d := a ∘ e.symm
  have hd : ∏ i, d i = 1 := by
    rw [show (∏ i, d i) = ∏ i, a i from Equiv.prod_comp e.symm a, Fintype.prod_sum_type]
    simp [a, hs]
  refine ⟨⟨d, hd⟩, fun i ↦ ?_⟩
  simp [d, a]

/-- In odd dimension the sign on the unpaired coordinate compensates
for the product of the prescribed plane signs. -/
theorem exists_odd_detOne_plane_reversals (e : (Unit ⊕ (Fin r ⊕ Fin r)) ≃ J)
    (s : Fin r → ℤˣ) :
    ∃ d : determinantOneDiagonalSigns J,
      ∀ i, d.val (e (.inr (.inl i))) = 1 ∧ d.val (e (.inr (.inr i))) = s i := by
  let a : Unit ⊕ (Fin r ⊕ Fin r) → ℤˣ :=
    Sum.elim (fun _ ↦ (∏ i, s i)⁻¹) (Sum.elim (fun _ ↦ 1) s)
  let d := a ∘ e.symm
  have hd : ∏ i, d i = 1 := by
    rw [show (∏ i, d i) = ∏ i, a i from Equiv.prod_comp e.symm a, Fintype.prod_sum_type]
    simp [a, Fintype.prod_sum_type]
  refine ⟨⟨d, hd⟩, fun i ↦ ?_⟩
  simp [d, a]

variable {G K : Type*} [Group G] [TopologicalSpace G]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K]

/-- Conjugation of a projected rotation lifts to conjugation through the
identity. The conclusion applies both to preserving and reversing the
sense of rotation. -/
theorem conjugate_lifted_plane_rotation_of_covering
    (p : K →* G) (hp : IsCoveringMap (p : K → G)) (γ : ℝ → K)
    (hγ : Continuous γ) (h0 : γ 0 = 1)
    (g : K) (ε : Bool)
    (hproj : ∀ t, p g * p (γ t) * (p g)⁻¹ = p (γ (if ε then t else -t))) :
    ∀ t, g * γ t * g⁻¹ = γ (if ε then t else -t) := by
  let f (t : ℝ) := g * γ t * g⁻¹
  let h (t : ℝ) := γ (if ε then t else -t)
  have hf : Continuous f := (continuous_const.mul hγ).mul continuous_const
  have hh : Continuous h := by
    cases ε
    · change Continuous (γ ∘ fun t : ℝ ↦ -t)
      exact hγ.comp continuous_neg
    · simpa only [h, if_true] using hγ
  have hm : p ∘ f = p ∘ h := by
    funext t
    simpa only [Function.comp_apply, f, h, map_mul, map_inv] using hproj t
  have he : f 0 = h 0 := by simp [f, h, h0]
  exact congrFun (hp.eq_of_comp_eq hf hh (a := (0 : ℝ)) hm he)

/-- Identity-based conjugation of rotations in a double cover. -/
theorem conjugate_lifted_plane_rotation
    (C : RealCoveringGroup.AlgebraicDoubleCover G K)
    (hp : IsCoveringMap (C.proj : K → G)) (γ : ℝ → K)
    (hγ : Continuous γ) (h0 : γ 0 = 1)
    (g : K) (ε : Bool)
    (hproj : ∀ t, C.proj g * C.proj (γ t) * (C.proj g)⁻¹ =
      C.proj (γ (if ε then t else -t))) :
    ∀ t, g * γ t * g⁻¹ = γ (if ε then t else -t) :=
  conjugate_lifted_plane_rotation_of_covering C.proj hp γ hγ h0 g ε hproj

/-- An element centralizing a lifted half rotation cannot reverse that
rotation when its lift at $2\pi$ is the nontrivial element of the
covering kernel. -/
theorem preserves_plane_of_commutes_lifted_half_rotation
    (C : RealCoveringGroup.AlgebraicDoubleCover G K)
    (γ : ℝ → K) (h0 : γ 0 = 1) (hmul : ∀ s t, γ (s + t) = γ s * γ t)
    (hz : γ (2 * Real.pi) = C.z)
    (g : K) (ε : Bool) (hc : Commute g (γ Real.pi))
    (hconj : ∀ t, g * γ t * g⁻¹ = γ (if ε then t else -t)) :
    ε = true := by
  cases ε
  · exfalso
    have hs : γ Real.pi = γ (-Real.pi) := by
      have h := hconj Real.pi
      simpa only [hc.eq, mul_assoc, mul_inv_cancel, mul_one, Bool.false_eq_true, if_false] using h
    have hm : γ Real.pi * γ (-Real.pi) = 1 := by rw [← hmul, add_neg_cancel, h0]
    apply C.z_ne_one
    calc
      C.z = γ (Real.pi + Real.pi) := by rw [← hz, two_mul]
      _ = γ Real.pi * γ (-Real.pi) := by rw [hmul, ← hs]
      _ = 1 := hm
  · rfl

variable {F : Type*} [AddCommGroup F] [Module ℂ F]

/-- Reversal of a lifted plane negates the normalized endpoint action in
a genuine representation. -/
theorem typeA_endpoint_sign_conjugation
    (μ : Representation ℂ K F) (γ : ℝ → K) (h0 : γ 0 = 1)
    (hadd : ∀ s t, γ (s + t) = γ s * γ t)
    (hg : μ (γ (2 * Real.pi)) = -1) (g : K) (ε : Bool)
    (hconj : ∀ t, g * γ t * g⁻¹ = γ (if ε then t else -t)) :
    let T := LinearMap.GeneralLinearGroup.toLinearEquiv (μ.asGroupHom g)
    let A := Complex.I • μ (γ Real.pi)
    ∀ v, A (T v) = (if ε then 1 else (-1 : ℂ)) • T (A v) := by
  intro T A v
  have hs : μ (γ Real.pi) * μ (γ Real.pi) = -1 := by
    rw [← map_mul, ← hadd, ← two_mul, hg]
  have hl : μ (γ (-Real.pi)) * μ (γ Real.pi) = 1 := by
    rw [← map_mul, ← hadd, neg_add_cancel, h0, map_one]
  have hn : μ (γ (-Real.pi)) = -μ (γ Real.pi) := by
    calc
      _ = μ (γ (-Real.pi)) * (μ (γ Real.pi) * -μ (γ Real.pi)) := by
        rw [mul_neg, hs, neg_neg, mul_one]
      _ = -μ (γ Real.pi) := by rw [← mul_assoc, hl, one_mul]
  have hc := congrArg μ ((mul_inv_eq_iff_eq_mul).mp (hconj Real.pi))
  simp only [map_mul] at hc
  change Complex.I • μ (γ Real.pi) (μ g v) =
    (if ε then 1 else (-1 : ℂ)) • μ g (Complex.I • μ (γ Real.pi) v)
  rw [map_smul]
  cases ε
  · simp only [Bool.false_eq_true, if_false, hn, neg_mul] at hc
    change Complex.I • μ (γ Real.pi) (μ g v) =
      (-1 : ℂ) • Complex.I • μ g (μ (γ Real.pi) v)
    rw [neg_one_smul, ← smul_neg]
    congr 1
    have he := DFunLike.congr_fun hc v
    change μ g (μ (γ Real.pi) v) = -(μ (γ Real.pi) (μ g v)) at he
    simpa only [neg_neg] using (congrArg (fun x : F ↦ -x) he).symm
  · simp only [if_true] at hc
    change Complex.I • μ (γ Real.pi) (μ g v) = (1 : ℂ) • Complex.I • μ g (μ (γ Real.pi) v)
    rw [one_smul]
    congr 1
    exact (DFunLike.congr_fun hc v).symm

end Langlands.RealCoveringGroups
