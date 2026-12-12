import LanglandsLean.RepresentationTheory.RealCoveringGroups.ImaginaryParameterGroupCentralizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalInducingParameterWeylAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactWeylRepresentatives

/-! # Representatives of the adjoint parameter orbit lie in the imaginary-parameter Levi -/

noncomputable section

open LieAlgebra LieModule
open scoped ContDiff Manifold ComplexConjugate

namespace Langlands.RealCoveringGroups

variable {E H G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G] [AddCommGroup A] [Module ℝ A]

local notation "L" => GroupLieAlgebra I G


local instance originalImaginaryWeylTangentFinite : FiniteDimensional ℝ L :=
  inferInstanceAs (FiniteDimensional ℝ E)

set_option backward.isDefEq.respectTransparency false in
/-- In the original inducing coordinates, a group representative of
a Weyl element carrying the negative conjugate to the parameter lies
in the imaginary-parameter Levi.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem mem_imaginaryParameterGroupCentralizer_of_original_weylOrbit_negConj
    [IsKilling ℝ L] (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a L] (c₀ : a ≃ₗ[ℝ] A) (ν : A →ₗ[ℝ] ℂ)
    (w : (IsKilling.rootSystem a).weylGroup) (g : G)
    (hg : ∀ X : a, LieGroups.lieAdjoint (I := I) g (X : L) =
      (RootPairing.Equiv.coweightEquiv (IsKilling.rootSystem a)
        (IsKilling.rootSystem a) w.1 X : L)) :
    let : MulAction (IsKilling.rootSystem a).weylGroup (A →ₗ[ℝ] ℂ) :=
      originalComplexInducingParameterAction a c₀
    ν = w • (-(Complex.conjAe.toLinearEquiv.toLinearMap.comp ν)) →
      g ∈ imaginaryParameterGroupCentralizer a (ν.comp c₀.toLinearMap) := by
  intro _ hν
  let P := IsKilling.rootSystem a
  let e := RootPairing.Equiv.coweightEquiv P P w.1
  let Hν := imaginaryParameterElement a (ν.comp c₀.toLinearMap)
  let d := IsKilling.cartanEquivDual a
  have hd (X : a) : d Hν X = (ν (c₀ X)).im := by
    change d (d.symm (Complex.imLm.comp (ν.comp c₀.toLinearMap))) X = _
    rw [d.apply_symm_apply]
    rfl
  have him (X : a) : (ν (c₀ (e X))).im = (ν (c₀ X)).im := by
    have h := DFunLike.congr_fun hν (c₀ X)
    change ν (c₀ X) = -conj (ν (c₀ (e (c₀.symm (c₀ X))))) at h
    rw [c₀.symm_apply_apply] at h
    simpa using (congrArg Complex.im h).symm
  have he : e Hν = Hν := by
    apply d.injective
    apply LinearMap.ext
    intro X
    obtain ⟨Y, rfl⟩ := e.surjective X
    have hB := LieAlgebra.killingForm_of_equiv_apply
      (LieGroups.lieAdjointEquiv (I := I) g) (Hν : L) (Y : L)
    change killingForm ℝ L (LieGroups.lieAdjoint (I := I) g (Hν : L))
      (LieGroups.lieAdjoint (I := I) g (Y : L)) = _ at hB
    rw [hg Hν, hg Y] at hB
    change d (e Hν) (e Y) = d Hν Y at hB
    exact hB.trans ((hd Y).trans ((him Y).symm.trans (hd (e Y)).symm))
  apply (mem_centralizer_exp_line_iff (I := I) Hν g).mpr
  exact (hg Hν).trans (congrArg Subtype.val he)

set_option backward.isDefEq.respectTransparency false in
/-- Representatives of the real root reflections in the given group
produce a representative of the parameter-orbit witness in the Levi.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem exists_weyl_representative_in_imaginaryParameterGroupCentralizer
    {K : Type*} [Group K] [IsKilling ℝ L] (j : K →* G)
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (hR : ∀ α : a.root, ∃ t : K, ∀ X : a,
      LieGroups.lieAdjoint (I := I) (j t) (X : L) =
        (X : L) - α.1 X • (IsKilling.coroot α.1 : L))
    (c₀ : a ≃ₗ[ℝ] A) (ν : A →ₗ[ℝ] ℂ) (w : (IsKilling.rootSystem a).weylGroup) :
    let : MulAction (IsKilling.rootSystem a).weylGroup (A →ₗ[ℝ] ℂ) :=
      originalComplexInducingParameterAction a c₀
    ν = w • (-(Complex.conjAe.toLinearEquiv.toLinearMap.comp ν)) →
      ∃ t : K, j t ∈ imaginaryParameterGroupCentralizer a (ν.comp c₀.toLinearMap) ∧
        ∀ X : a, LieGroups.lieAdjoint (I := I) (j t) (X : L) =
          (RootPairing.Equiv.coweightEquiv (IsKilling.rootSystem a)
            (IsKilling.rootSystem a) w.1 X : L) := by
  intro _ hν
  let r (t : K) := LieGroups.lieAdjointEquiv (I := I) (j t)
  have h1 (X : L) : r 1 X = X := by
    simp only [r, map_one, LieGroups.lieAdjointEquiv_one, LieEquiv.refl_apply]
  have hm (t s : K) (X : L) : r (t * s) X = r t (r s X) := by
    simp only [r, map_mul, LieGroups.lieAdjointEquiv_mul, LieEquiv.trans_apply]
  obtain ⟨t, ht⟩ := exists_compact_representative_of_split_weylGroup a r h1 hm hR w
  have he : ∀ X : a, LieGroups.lieAdjoint (I := I) (j t) (X : L) =
      (RootPairing.Equiv.coweightEquiv (IsKilling.rootSystem a)
        (IsKilling.rootSystem a) w.1 X : L) := fun X ↦ (ht X).symm
  exact ⟨t, mem_imaginaryParameterGroupCentralizer_of_original_weylOrbit_negConj
    a c₀ ν w (j t) he hν, he⟩

end Langlands.RealCoveringGroups
