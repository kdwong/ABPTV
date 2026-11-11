import LanglandsLean.RepresentationTheory.RealCoveringGroups.ImaginaryParameterCentralizer
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Determinant

/-!
# Positive root spaces for the imaginary parameter

The home entry is `unitary_shimura.cocharacter_conjugation`.
-/

noncomputable section

open LieAlgebra LieModule Module

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

private theorem diagonal_commutator_apply {n : ℕ} (w : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (⁅Matrix.diagonal w, X⁆ : Matrix (Fin n) (Fin n) ℝ) i j =
      (w i - w j) * X i j := by
  change (Matrix.diagonal w * X - X * Matrix.diagonal w) i j = _
  rw [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, sub_mul, mul_comm (w j)]

section SplitCartan

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
  (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
  (ν : a →ₗ[ℝ] ℂ)

/-- A root is positive on the imaginary-parameter element exactly when
the imaginary part of the parameter is positive on its coroot.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem root_imaginaryParameterElement_pos_iff (α : Weight ℝ a L) (hα : α.IsNonZero) :
    0 < α (imaginaryParameterElement a ν) ↔ 0 < (ν (IsKilling.coroot α)).im := by
  have hn := root_imaginaryParameterElement_nonneg_iff a ν α hα
  have hz := root_imaginaryParameterElement_eq_zero_iff a ν α hα
  constructor
  · intro h
    exact lt_of_le_of_ne (hn.mp h.le) (fun hz' ↦ h.ne' (hz.mpr hz'.symm))
  · intro h
    exact lt_of_le_of_ne (hn.mpr h.le) (fun hz' ↦ h.ne' (hz.mp hz'.symm))
set_option maxHeartbeats 1200000 in
/-- Under a faithful matrix realization in which the imaginary-parameter
element is diagonal, strictly weight-raising elements form the sum of
the root spaces having positive imaginary coroot value.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem strictWeightRaising_eq_iSup_positiveRootSpace
    {n : ℕ} (D : L →ₗ⁅ℝ⁆ Matrix (Fin n) (Fin n) ℝ) (hD : Function.Injective D)
    (w : Fin n → ℝ) (hH : D (imaginaryParameterElement a ν : L) = Matrix.diagonal w)
    (V : Submodule ℝ L) (hV : ∀ x : L, x ∈ V ↔ ∀ i j, w i ≤ w j → D x i j = 0) :
    V = ⨆ α : {α : a.root // 0 < (ν (IsKilling.coroot α.1)).im},
      (rootSpace a α.1.1).toSubmodule := by
  classical
  let H := imaginaryParameterElement a ν
  have hDH : D (H : L) = Matrix.diagonal w := hH
  have he (α : Weight ℝ a L) {x : L} (hx : x ∈ rootSpace a α) (i j : Fin n) :
      (w i - w j) * D x i j = α H * D x i j := by
    have hb := D.map_lie (H : L) x
    have hlie := IsKilling.lie_eq_smul_of_mem_rootSpace hx H
    change ⁅(H : L), x⁆ = α H • x at hlie
    rw [hlie, map_smul, hDH] at hb
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) hb
    rwa [Matrix.smul_apply, smul_eq_mul, diagonal_commutator_apply, eq_comm] at h
  let W : LieSubmodule ℝ a L := {
    toSubmodule := V
    lie_mem := by
      intro x y hy
      have hcomm : ⁅(H : L), (x : L)⁆ = 0 := congrArg Subtype.val (trivial_lie_zero a a H x)
      have hxblock (i j : Fin n) (h : w i ≠ w j) : D (x : L) i j = 0 := by
        have hb := D.map_lie (H : L) (x : L)
        rw [hcomm, map_zero, hDH] at hb
        have hh := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j) hb
        rw [diagonal_commutator_apply, Matrix.zero_apply, eq_comm] at hh
        exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr h)
      apply (hV _).mpr
      intro i j hij
      change D (⁅(x : L), y⁆ : L) i j = 0
      rw [D.map_lie]
      change (D (x : L) * D y - D y * D (x : L)) i j = 0
      rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
      have h₁ : (∑ k, D (x : L) i k * D y k j) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        by_cases hw : w i = w k
        · rw [(hV y).mp hy k j (hw ▸ hij), mul_zero]
        · rw [hxblock i k hw, zero_mul]
      have h₂ : (∑ k, D y i k * D (x : L) k j) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        by_cases hw : w k = w j
        · rw [(hV y).mp hy i k (hw.symm ▸ hij), zero_mul]
        · rw [hxblock k j hw, mul_zero]
      rw [h₁, h₂, sub_zero] }
  refine le_antisymm ?_ ?_
  · change W.toSubmodule ≤ _
    have hd := congrArg LieSubmodule.toSubmodule (eq_iSup_inf_genWeightSpace (N := W))
    rw [hd, LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun α x hx ↦ ?_
    change x ∈ V ∧ x ∈ rootSpace a α at hx
    by_cases hpos : 0 < α H
    · have hα : α.IsNonZero := by
        intro hzero
        have hz := (Weight.coe_eq_zero_iff α).mpr hzero
        have hh := congrArg (fun f : a → ℝ ↦ f H) hz
        exact hpos.ne' hh
      let β : a.root := ⟨α, by simpa [LieSubalgebra.root] using hα⟩
      let γ : {α : a.root // 0 < (ν (IsKilling.coroot α.1)).im} :=
        ⟨β, (root_imaginaryParameterElement_pos_iff a ν α hα).mp hpos⟩
      exact (le_iSup (fun γ : {α : a.root // 0 < (ν (IsKilling.coroot α.1)).im} ↦
        (rootSpace a γ.1.1).toSubmodule) γ) hx.2
    · suffices hzero : x = 0 by simp [hzero]
      apply hD
      rw [map_zero]
      apply Matrix.ext
      intro i j
      rw [Matrix.zero_apply]
      by_cases hij : w i ≤ w j
      · exact (hV x).mp hx.1 i j hij
      · by_contra hne
        have hdiff := mul_right_cancel₀ hne (he α hx.2 i j)
        exact hpos (by linarith)
  · refine iSup_le fun α x hx ↦ (hV x).mpr ?_
    intro i j hij
    by_contra hne
    have hdiff := mul_right_cancel₀ hne (he α.1.1 hx i j)
    have hpos := (root_imaginaryParameterElement_pos_iff a ν α.1.1
      (a.isNonZero_coe_root α.1)).mpr α.2
    linarith

/-- If an endomorphism of a sum of distinct root spaces acts on each
summand by a scalar, its determinant is the product of those scalars.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem det_eq_prod_of_rootSpace_scalars {ι : Type*} [Fintype ι]
    (α : ι → a.root) (hα : Function.Injective α)
    (V : Submodule ℝ L) (hV : V = ⨆ i, (rootSpace a (α i).1).toSubmodule)
    (T : Module.End ℝ V) (c : ι → ℝ)
    (hT : ∀ (i : ι) (v : V), (v : L) ∈ rootSpace a (α i).1 → T v = c i • v) :
    LinearMap.det T = ∏ i, c i := by
  classical
  have hr (i : ι) : ∃ x : L, x ∈ rootSpace a (α i).1 ∧ x ≠ 0 := by
    by_contra! h
    apply (α i).1.genWeightSpace_ne_bot
    rw [LieSubmodule.eq_bot_iff]
    exact h
  choose x hx hx₀ using hr
  let v (i : ι) : V := ⟨x i, hV ▸ (le_iSup (fun j ↦ (rootSpace a (α j).1).toSubmodule) i) (hx i)⟩
  have hi : iSupIndep (fun i ↦ (rootSpace a (α i).1).toSubmodule) := by
    rw [LieSubmodule.iSupIndep_toSubmodule]
    exact (iSupIndep_genWeightSpace' ℝ a L).comp (Subtype.val_injective.comp hα)
  have hli : LinearIndependent ℝ v :=
    (hi.linearIndependent _ hx hx₀).of_comp V.subtype
  have hspan : (⊤ : Submodule ℝ V) ≤ Submodule.span ℝ (Set.range v) := by
    apply (Submodule.map_le_map_iff_of_injective V.subtype_injective _ _).mp
    rw [Submodule.map_top, Submodule.range_subtype, Submodule.map_span, ← Set.range_comp]
    change V ≤ Submodule.span ℝ (Set.range x)
    rw [hV]
    refine iSup_le fun i ↦ ?_
    have hd := IsKilling.finrank_rootSpace_eq_one (α i).1 (a.isNonZero_coe_root (α i))
    rw [eq_span_singleton_of_mem_of_finrank_eq_one hd (hx i) (hx₀ i)]
    exact Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨i, rfl⟩)
  let b := Basis.mk hli hspan
  have hb (i : ι) : b i = v i := Basis.mk_apply hli hspan i
  have hmat : LinearMap.toMatrix b b T = Matrix.diagonal c := by
    apply Matrix.ext
    intro i j
    rw [LinearMap.toMatrix_apply, hb, hT j (v j) (hx j), ← hb, map_smul, Basis.repr_self]
    by_cases hij : i = j
    · subst j
      simp
    · simp [Matrix.diagonal_apply_ne c hij, Finsupp.single_eq_of_ne hij]
  rw [← LinearMap.det_toMatrix b, hmat, Matrix.det_diagonal]
end SplitCartan
end Langlands.RealCoveringGroups
