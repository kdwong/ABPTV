import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.LongestElement
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The canonical FPP direction in the original real root space

The direction is defined by its simple-coroot evaluations, using the perfect
pairing and the actual coroot basis. No coordinates or Dynkin classification
are assumed. These assertions belong to task 11 of the fixed inventory.
-/

noncomputable section

open RootPairing Module

namespace Langlands.RealCoveringGroups

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  (P : RootPairing ι ℝ X Y) [P.IsRootSystem] [P.IsCrystallographic]
  [P.IsReduced] (b : P.Base)

/-- Every prescribed list of simple-coroot evaluations determines a unique
weight in the actual root space. -/
theorem exists_weight_with_simple_coroot_values (c : b.support → ℝ) :
    ∃ ξ : X, ∀ i : b.support, P.toLinearMap ξ (P.coroot i) = c i := by
  let f : Y →ₗ[ℝ] ℝ := b.toCoweightBasis.constr ℝ c
  refine ⟨P.toPerfPair.symm f, ?_⟩
  intro i
  change P.toPerfPair (P.toPerfPair.symm f) (P.coroot i) = c i
  rw [LinearEquiv.apply_symm_apply]
  simpa only [b.toCoweightBasis_apply] using b.toCoweightBasis.constr_basis ℝ c i

/-- Opposition invariance of the simple-coroot values implies that the
longest element reverses the weight. -/
theorem longest_reverses_of_opposition_coroot_values
    (w₀ : P.weylGroup)
    (hw₀ : ∀ i, b.IsPos i → ¬ b.IsPos (P.weylGroupToPerm w₀ i))
    (ξ : X) :
    letI := P.indexNeg
    ∀ (op : Equiv.Perm b.support)
      (_hop : ∀ i : b.support, (op i : ι) = -(P.weylGroupToPerm w₀ i)),
      (∀ i : b.support, P.toLinearMap ξ (P.coroot (op i)) =
        P.toLinearMap ξ (P.coroot i)) → w₀ • ξ = -ξ := by
  let := P.indexNeg
  intro op hop hinv
  have hw2 := chamber_reversing_weyl_square_eq_one P b w₀ hw₀
  apply P.toPerfPair.injective
  apply b.toCoweightBasis.ext
  intro i
  rw [b.toCoweightBasis_apply]
  change P.toLinearMap (w₀ • ξ) (P.coroot i) = P.toLinearMap (-ξ) (P.coroot i)
  have he := P.coroot'_weylGroupToPerm_smul w₀ (P.weylGroupToPerm w₀ i) ξ
  have hwi : P.weylGroupToPerm w₀ (P.weylGroupToPerm w₀ i) = (i : ι) := by
    have h := congrArg (fun w : P.weylGroup ↦ P.weylGroupToPerm w i) hw2
    simpa only [map_mul, Equiv.Perm.mul_apply, map_one, Equiv.Perm.one_apply] using h
  change P.toLinearMap (w₀ • ξ) (P.coroot (P.weylGroupToPerm w₀
    (P.weylGroupToPerm w₀ i))) = P.toLinearMap ξ (P.coroot (P.weylGroupToPerm w₀ i)) at he
  rw [hwi] at he
  have hneg : P.weylGroupToPerm w₀ i = -(op i : ι) := by rw [hop, neg_neg]
  rw [he, hneg, show P.coroot (-(op i : ι)) = -P.coroot (op i) from
    (P.coroot_reflectionPerm _ _).trans (P.coreflection_apply_self _), map_neg, hinv, map_neg]
  rfl

/-- The Hermitian opposition condition preserves all simple-coroot
coordinates under the opposition permutation. -/
theorem opposition_coroot_values_of_longest_reverses
    (w₀ : P.weylGroup) (ν : X) (hν : w₀ • ν = -ν) :
    letI := P.indexNeg
    ∀ (op : Equiv.Perm b.support)
      (_hop : ∀ i : b.support, (op i : ι) = -(P.weylGroupToPerm w₀ i)),
      ∀ i : b.support, P.toLinearMap ν (P.coroot (op i)) =
        P.toLinearMap ν (P.coroot i) := by
  let := P.indexNeg
  intro op hop i
  have he := P.coroot'_weylGroupToPerm_smul w₀ i ν
  change P.toLinearMap (w₀ • ν) (P.coroot (P.weylGroupToPerm w₀ i)) =
    P.toLinearMap ν (P.coroot i) at he
  rw [hν, map_neg] at he
  rw [hop, show P.coroot (-(P.weylGroupToPerm w₀ i)) =
    -P.coroot (P.weylGroupToPerm w₀ i) from
      (P.coroot_reflectionPerm _ _).trans (P.coreflection_apply_self _), map_neg]
  exact he

/-- The indicator of the violated simple coroots is a nonzero dominant
weight, fixed by their complementary simple reflections and reversed by
the longest element. -/
theorem exists_canonical_fpp_direction
    (w₀ : P.weylGroup)
    (hw₀ : ∀ i, b.IsPos i → ¬ b.IsPos (P.weylGroupToPerm w₀ i))
    (ν : X) :
    letI := P.indexNeg
    ∀ (op : Equiv.Perm b.support)
      (hop : ∀ i : b.support, (op i : ι) = -(P.weylGroupToPerm w₀ i)),
      (∀ i : b.support, P.toLinearMap ν (P.coroot (op i)) =
        P.toLinearMap ν (P.coroot i)) →
      (∃ i : b.support, 1 < P.toLinearMap ν (P.coroot i)) →
      ∃ η : X, η ≠ 0 ∧ w₀ • η = -η ∧
        ∀ i : b.support, P.toLinearMap η (P.coroot i) =
          if 1 < P.toLinearMap ν (P.coroot i) then 1 else 0 := by
  classical
  let := P.indexNeg
  intro op hop hν hbad
  obtain ⟨η, hη⟩ := exists_weight_with_simple_coroot_values P b
    (fun i ↦ if 1 < P.toLinearMap ν (P.coroot i) then 1 else 0)
  refine ⟨η, ?_, ?_, hη⟩
  · obtain ⟨i, hi⟩ := hbad
    intro hz
    have h := hη i
    simp [hz, hi] at h
  · apply longest_reverses_of_opposition_coroot_values P b w₀ hw₀ η op hop
    intro i
    rw [hη, hη, hν]

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.exists_canonical_fpp_direction
