import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Trace

/-! # Comparison of a real Lie character with the parabolic adjoint trace -/

noncomputable section

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false in
/-- A bracket-vanishing real linear functional on an injected Lie algebra
agrees with its adjoint trace if the two agree above the Cartan summand
and the remaining image is spanned by nonzero Cartan weight spaces.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem realLieCharacter_eq_trace_ad_of_cartan_root_span
    {P G J : Type*} [LieRing P] [LieAlgebra ℝ P] [LieRing G] [LieAlgebra ℝ G]
    (f : P →ₗ⁅ℝ⁆ G) (hf : Function.Injective f) (a : LieSubalgebra ℝ G)
    (R : J → Submodule ℝ G) (α : J → a →ₗ[ℝ] ℝ)
    (hα : ∀ j, α j ≠ 0)
    (hweight : ∀ (j : J) (H : a) (x : G), x ∈ R j → ⁅(H : G), x⁆ = α j H • x)
    (hspan : f.toLinearMap.range = a.toSubmodule ⊔ ⨆ j, R j)
    (D : P →ₗ[ℝ] ℝ) (hD : ∀ X Y : P, D ⁅X, Y⁆ = 0)
    (hCartan : ∀ X : P, f X ∈ a → D X = LinearMap.trace ℝ P (LieAlgebra.ad ℝ P X))
    (X : P) : D X = LinearMap.trace ℝ P (LieAlgebra.ad ℝ P X) := by
  classical
  let T : P →ₗ[ℝ] ℝ := (LinearMap.trace ℝ P).comp (LieAlgebra.ad ℝ P).toLinearMap
  let E := D - T
  have hT (Y Z : P) : T ⁅Y, Z⁆ = 0 := by
    change LinearMap.trace ℝ P (LieAlgebra.ad ℝ P ⁅Y, Z⁆) = 0
    rw [(LieAlgebra.ad ℝ P).map_lie, LinearMap.trace_lie]
  have hE (Y Z : P) : E ⁅Y, Z⁆ = 0 := by
    change D ⁅Y, Z⁆ - T ⁅Y, Z⁆ = 0
    rw [hD, hT, sub_zero]
  have hA : a.toSubmodule ≤ f.toLinearMap.range := by rw [hspan]; exact le_sup_left
  have hR (j : J) : R j ≤ f.toLinearMap.range := by
    rw [hspan]
    exact (le_iSup R j).trans le_sup_right
  have hImage : f.toLinearMap.range ≤ E.ker.map f.toLinearMap := by
    rw [hspan]
    refine sup_le ?_ (iSup_le fun j ↦ ?_)
    · intro y hy
      obtain ⟨Y, hY⟩ := hA hy
      have hY' : f Y ∈ a := hY ▸ hy
      refine ⟨Y, LinearMap.mem_ker.mpr ?_, hY⟩
      change D Y - LinearMap.trace ℝ P (LieAlgebra.ad ℝ P Y) = 0
      exact sub_eq_zero.mpr (hCartan Y hY')
    · intro y hy
      obtain ⟨Y, hY⟩ := hR j hy
      obtain ⟨H, hH⟩ : ∃ H : a, α j H ≠ 0 := by
        by_contra! h
        apply hα j
        ext H
        exact h H
      obtain ⟨Z, hZ⟩ := hA H.property
      have hbr : ⁅Z, Y⁆ = α j H • Y := by
        apply hf
        rw [f.map_lie, map_smul, show f Z = (H : G) from hZ, show f Y = y from hY]
        exact hweight j H y hy
      have hz := hE Z Y
      rw [hbr, map_smul, smul_eq_mul] at hz
      exact ⟨Y, LinearMap.mem_ker.mpr ((mul_eq_zero.mp hz).resolve_left hH), hY⟩
  obtain ⟨Y, hY, hYX⟩ := hImage (LinearMap.mem_range_self f.toLinearMap X)
  have heq : Y = X := hf hYX
  subst Y
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp hY)

set_option backward.isDefEq.respectTransparency false in
/-- The adjoint trace on an injected finite-dimensional Lie algebra is
the sum of the eigenvalues with their multiplicities in a direct sum of
ambient eigenspaces spanning its image.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem trace_ad_eq_sum_of_lifted_eigenspaces
    {P G J : Type*}
    [LieRing P] [LieAlgebra ℝ P] [FiniteDimensional ℝ P]
    [LieRing G] [LieAlgebra ℝ G] [Fintype J]
    (f : P →ₗ⁅ℝ⁆ G) (hf : Function.Injective f) (R : J → Submodule ℝ G)
    (hInd : iSupIndep R) (hspan : f.toLinearMap.range = ⨆ j, R j)
    (X : P) (weight : J → ℝ)
    (hEig : ∀ j y, y ∈ R j → ⁅f X, y⁆ = weight j • y) :
    LinearMap.trace ℝ P (LieAlgebra.ad ℝ P X) =
      ∑ j, weight j * (Module.finrank ℝ (R j) : ℝ) := by
  classical
  let S (j : J) := (R j).comap f.toLinearMap
  have hMap (j : J) : (S j).map f.toLinearMap = R j :=
    Submodule.map_comap_eq_of_le (hspan.symm ▸ le_iSup R j)
  have hSup : (⨆ j, S j) = ⊤ := by
    apply Submodule.map_injective_of_injective (f := f.toLinearMap) hf
    rw [Submodule.map_iSup, Submodule.map_top]
    simp only [hMap, hspan]
  have hInd' : iSupIndep S := by
    apply iSupIndep_def.mpr
    intro j
    rw [disjoint_iff]
    apply Submodule.map_injective_of_injective (f := f.toLinearMap) hf
    rw [Submodule.map_inf _ hf, Submodule.map_bot]
    apply disjoint_iff.mp
    simpa only [Submodule.map_iSup, hMap] using (iSupIndep_def.mp hInd) j
  have hInt := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hInd' hSup
  let A := LieAlgebra.ad ℝ P X
  have hA (j : J) (y : P) (hy : y ∈ S j) : A y = weight j • y := by
    apply hf
    change f ⁅X, y⁆ = f (weight j • y)
    rw [f.map_lie, map_smul]
    exact hEig j (f y) hy
  have hstable (j : J) : Set.MapsTo A (S j) (S j) := by
    intro y hy
    rw [hA j y hy]
    exact (S j).smul_mem _ hy
  change LinearMap.trace ℝ P A = _
  rw [LinearMap.trace_eq_sum_trace_restrict hInt hstable]
  apply Finset.sum_congr rfl
  intro j _
  have hblock : A.restrict (hstable j) = weight j • LinearMap.id := by
    ext y
    exact hA j y y.property
  have hdim := (Submodule.equivMapOfInjective f.toLinearMap hf (S j)).finrank_eq
  rw [hMap] at hdim
  rw [hblock, map_smul, LinearMap.trace_id, smul_eq_mul, hdim]

end Langlands.RealCoveringGroups
