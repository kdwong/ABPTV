import LanglandsLean.AlgebraicGroups.RootData.LieRootSystem
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.ReductiveRootNormalization

/-!
# Coroot identification from the differentiated reflection

The home comparison is `unitary_shimura.algebraic_coroot_differential`, in
`RepresentationTheory.HarishChandra`. The theorem below proves the
linear-algebra step of that comparison: a normalized reflection preserving
the intrinsic Killing form has Mathlib's existing canonical Lie coroot as
its reflection vector.

The original algebraic coroot and representative of the algebraic reflection
are not constructed in this file. In particular, this constituent is
deliberately unmarked: it is not a witness for the full algebraic comparison.
No new root, coroot, or Weyl action is defined.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

open LieAlgebra LieModule

variable {K L : Type*} [Field K] [CharZero K]
  [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [IsKilling K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]

section Derived

variable {k g : Type*} [Field k] [CharZero k] [LieRing g] [LieAlgebra k g]
  [FiniteDimensional k g] [IsKilling k (derivedSeries k g 1)]
  (a : LieSubalgebra k g)
  [(a.comap (derivedSeries k g 1).incl).IsCartanSubalgebra]
  [IsTriangularizable k (a.comap (derivedSeries k g 1).incl) (derivedSeries k g 1)]

/-- An automorphism preserving the ambient Cartan and fixing a root kernel
acts on the Cartan by the identity or by the canonical root reflection. -/
theorem lieEquiv_restrict_eq_id_or_reflection_of_fixes_root_ker
    (β : (a.comap (derivedSeries k g 1).incl).root) (χ : a →ₗ[k] k)
    (hβ : ∀ x : a.comap (derivedSeries k g 1).incl, β.1 x = χ ⟨x.1.1, x.2⟩)
    (f : g ≃ₗ⁅k⁆ g) (ha : ∀ x : a, f (x : g) ∈ a)
    (hfix : ∀ x : a, χ x = 0 → f (x : g) = (x : g)) :
    (∀ x : a, f (x : g) = (x : g)) ∨
      (∀ x : a, f (x : g) = (x : g) - χ x •
        (((IsKilling.coroot β.1 : a.comap (derivedSeries k g 1).incl) :
          derivedSeries k g 1) : g)) := by
  let D := derivedSeries k g 1
  let b := a.comap D.incl
  let h : b := IsKilling.coroot β.1
  let hA : a := ⟨h.1.1, h.2⟩
  let F := derivedLieEquiv f
  let y : b := ⟨F h.1, ha hA⟩
  let B := traceForm k b D
  have hβne : β.1.IsNonZero := b.isNonZero_coe_root β
  have htwo : β.1 h = 2 := IsKilling.root_apply_coroot hβne
  have hyorth : y ∈ B.orthogonal β.1.ker := by
    intro x hx
    have hx0 : β.1 x = 0 := hx
    have hFx : F x.1 = x.1 := by
      apply Subtype.ext
      exact hfix ⟨x.1.1, x.2⟩ ((hβ x).symm.trans hx0)
    change killingForm k D x.1 (F h.1) = 0
    rw [← hFx]
    exact (LieAlgebra.killingForm_of_equiv_apply F x.1 h.1).trans
      (IsKilling.traceForm_eq_zero_of_mem_ker_of_mem_span_coroot hx
        (Submodule.mem_span_singleton_self h))
  have hyspan : y ∈ k ∙ h := by
    rw [← IsKilling.orthogonal_span_coroot_eq_ker β.1,
      LinearMap.BilinForm.orthogonal_orthogonal
        (IsKilling.traceForm_cartan_nondegenerate k D b)
        (traceForm_isSymm k b D).isRefl] at hyorth
    exact hyorth
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hyspan
  have hBne : B h h ≠ 0 := by
    have hd := IsKilling.root_apply_cartanEquivDual_symm_ne_zero hβne
    change traceForm k b D (IsKilling.coroot β.1) h ≠ 0
    simpa [IsKilling.traceForm_coroot, htwo] using hd
  have hBy : B (c • h) (c • h) = B h h := by
    rw [hc]
    exact LieAlgebra.killingForm_of_equiv_apply F h.1 h.1
  have hc2 : c * c = 1 := by
    apply mul_right_cancel₀ hBne
    rw [one_mul, mul_assoc]
    simpa only [map_smul, LinearMap.smul_apply, smul_eq_mul] using hBy
  have hcpm : c = 1 ∨ c = -1 := by
    have hz : (c - 1) * (c + 1) = 0 := by linear_combination hc2
    rcases mul_eq_zero.mp hz with hz | hz
    · exact Or.inl (sub_eq_zero.mp hz)
    · exact Or.inr (eq_neg_of_add_eq_zero_left hz)
  have hfh : f (hA : g) = c • (hA : g) :=
    (congrArg (fun z : b ↦ (z.1 : g)) hc).symm
  have hf (x : a) : f (x : g) =
      (x : g) - (χ x / 2) • (hA : g) + (χ x / 2) • f (hA : g) := by
    let z : a := x - (χ x / 2) • hA
    have hz : χ z = 0 := by
      have hh : χ hA = 2 := (hβ h).symm.trans htwo
      simp only [z, map_sub, map_smul, hh, smul_eq_mul]
      ring
    have he := hfix z hz
    change f ((x : g) - (χ x / 2) • (hA : g)) = (x : g) - (χ x / 2) • (hA : g) at he
    rw [map_sub, map_smul] at he
    exact (sub_eq_iff_eq_add).mp he
  rcases hcpm with hc1 | hcm
  · left
    intro x
    rw [hf, hfh, hc1, one_smul, sub_add_cancel]
  · right
    intro x
    rw [hf, hfh, hcm, neg_one_smul]
    change (x : g) - (χ x / 2) • (hA : g) + (χ x / 2) • -(hA : g) =
      (x : g) - χ x • (hA : g)
    module

end Derived

end Langlands.RealCoveringGroups
