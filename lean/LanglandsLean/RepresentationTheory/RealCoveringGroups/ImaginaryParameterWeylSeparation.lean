import LanglandsLean.RepresentationTheory.RealCoveringGroups.ImaginaryParameterGroupCentralizer

/-! # Separation of roots and Weyl representatives by the imaginary parameter -/

noncomputable section

open LieAlgebra LieModule
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- A Cartan-preserving Lie automorphism preserving the imaginary part
of the parameter fixes its Killing-form dual.

Blueprint: unitary_shimura.imaginary_parameter_centralizer
-/
theorem imaginaryParameterElement_fixed_of_im_preserved
    {g : Type*} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsKilling ℝ g]
    (a : LieSubalgebra ℝ g) [a.IsCartanSubalgebra]
    (ν : a →ₗ[ℝ] ℂ) (e : g ≃ₗ⁅ℝ⁆ g) (f : a ≃ₗ[ℝ] a)
    (he : ∀ X : a, e (X : g) = (f X : g))
    (hν : ∀ X : a, (ν (f X)).im = (ν X).im) :
    e (imaginaryParameterElement a ν : g) = (imaginaryParameterElement a ν : g) := by
  let H := imaginaryParameterElement a ν
  let d := IsKilling.cartanEquivDual a
  have hd (X : a) : d H X = (ν X).im := by
    change d (d.symm (Complex.imLm.comp ν)) X = _
    rw [d.apply_symm_apply]
    rfl
  have hf : f H = H := by
    apply d.injective
    apply LinearMap.ext
    intro X
    obtain ⟨Y, rfl⟩ := f.surjective X
    have hB := LieAlgebra.killingForm_of_equiv_apply e (H : g) (Y : g)
    rw [he H, he Y] at hB
    change d (f H) (f Y) = d H Y at hB
    exact hB.trans ((hd Y).trans ((hν Y).symm.trans (hd (f Y)).symm))
  exact (he H).trans (congrArg Subtype.val hf)

/-- A coroot outside the imaginary-parameter Levi has nonreal
evaluation under the parameter.

Blueprint: unitary_shimura.imaginary_parameter_centralizer
-/
theorem parameter_coroot_not_real_of_rootSpace_not_le_imaginaryParameterCentralizer
    {g : Type*} [LieRing g] [LieAlgebra ℝ g] [FiniteDimensional ℝ g] [IsKilling ℝ g]
    (a : LieSubalgebra ℝ g) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a g]
    (ν : a →ₗ[ℝ] ℂ) (α : Weight ℝ a g) (hα : α.IsNonZero)
    (h : ¬ (rootSpace a α).toSubmodule ≤ (imaginaryParameterCentralizer a ν).toSubmodule)
    (r : ℝ) :
    ν (IsKilling.coroot α) ≠ (r : ℂ) := by
  intro hn
  apply h
  rw [rootSpace_le_imaginaryParameterCentralizer_iff a ν α hα, hn]
  simp

local instance imaginaryParameterWeylSeparationRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance imaginaryParameterWeylTangentFiniteDimensional
    {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [Group G] [TopologicalSpace G] [ChartedSpace H G] :
    FiniteDimensional ℝ (GroupLieAlgebra I G) :=
  inferInstanceAs (FiniteDimensional ℝ E)

set_option backward.isDefEq.respectTransparency false in
/-- A Cartan-normalizing group element carrying the parameter to its
negative complex conjugate belongs to the imaginary-parameter Levi.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem mem_imaginaryParameterGroupCentralizer_of_neg_conj
    {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
    [BoundarylessManifold I G] [T2Space G]
    [FiniteDimensional ℝ E] [IsKilling ℝ (GroupLieAlgebra I G)]
    (a : LieSubalgebra ℝ (GroupLieAlgebra I G)) [a.IsCartanSubalgebra]
    (ν : a →ₗ[ℝ] ℂ) (g : G) (f : a ≃ₗ[ℝ] a)
    (hg : ∀ X : a, LieGroups.lieAdjoint (I := I) g (X : GroupLieAlgebra I G) =
      (f X : GroupLieAlgebra I G))
    (hν : ∀ X : a, ν (f X) = -star (ν X)) :
    g ∈ imaginaryParameterGroupCentralizer a ν := by
  apply (mem_centralizer_exp_line_iff (I := I) (imaginaryParameterElement a ν) g).mpr
  exact imaginaryParameterElement_fixed_of_im_preserved a ν
    (LieGroups.lieAdjointEquiv (I := I) g) f hg (fun X ↦ by rw [hν]; simp)

end Langlands.RealCoveringGroups
