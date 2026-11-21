import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalInducingParameterWeylAction
import TauCeti.LinearAlgebra.RootSystem.Positive
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group

noncomputable section

open RootPairing LieAlgebra LieModule
open scoped ComplexConjugate

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- Every complex parameter admits a Weyl translate whose imaginary part
is nonnegative on the simple coroots.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem exists_original_weyl_translate_imaginary_dominant
    {L A : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [IsKilling ℝ L] [AddCommGroup A] [Module ℝ A]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (c : a ≃ₗ[ℝ] A) (ν : A →ₗ[ℝ] ℂ) (b : (IsKilling.rootSystem a).Base) :
    let : MulAction (IsKilling.rootSystem a).weylGroup (A →ₗ[ℝ] ℂ) :=
      originalComplexInducingParameterAction a c
    ∃ w : (IsKilling.rootSystem a).weylGroup,
      ∀ i ∈ b.support, 0 ≤ ((w • ν) (c (IsKilling.coroot i.1))).im := by
  classical
  intro _
  let P := IsKilling.rootSystem a
  let f (i : a.root) := (ν (c (P.coroot i))).im
  let : Finite P.weylGroup := RootPairing.finite_weylGroup P
  let : Fintype P.weylGroup := Fintype.ofFinite _
  let pos := TauCeti.posRootsFinset P b
  let value (w : P.weylGroup) := ∑ j ∈ pos, f (P.weylGroupToPerm w j)
  obtain ⟨w, _, hw⟩ := Finset.exists_max_image Finset.univ value ⟨1, Finset.mem_univ _⟩
  refine ⟨w⁻¹, fun i hi ↦ ?_⟩
  have hle := hw (w * weylGroup.ofIdx P i) (Finset.mem_univ _)
  let F (j : a.root) := f (P.weylGroupToPerm w j)
  change ∑ j ∈ pos, f (P.weylGroupToPerm (w * weylGroup.ofIdx P i) j) ≤ ∑ j ∈ pos, F j at hle
  simp only [P.weylGroupToPerm_mul_ofIdx_apply] at hle
  change ∑ j ∈ pos, F (P.reflectionPerm i j) ≤ ∑ j ∈ pos, F j at hle
  have hi' : i ∈ pos := (TauCeti.mem_posRootsFinset P b i).mpr (b.isPos_of_mem_support hi)
  rw [← Finset.sum_erase_add _ _ hi', ← Finset.sum_erase_add _ _ hi',
    TauCeti.sum_posRootsFinset_erase_comp_reflectionPerm P b hi F] at hle
  have hvalue (j : a.root) : F j = ((w⁻¹ • ν) (c (P.coroot j))).im := by
    change (ν (c (P.coroot (P.weylGroupToPerm w j)))).im =
      (ν (c ((Equiv.coweightEquiv P P (w⁻¹ : P.weylGroup).val) (c.symm (c (P.coroot j)))))).im
    rw [c.symm_apply_apply]
    apply congrArg (fun x : a ↦ (ν (c x)).im)
    change P.coroot (P.weylGroupToPerm w j) = (w⁻¹ : P.weylGroup).val.toHom.coweightMap (P.coroot j)
    rw [Hom.coroot_coweightMap_apply]
    change P.coroot (P.weylGroupToPerm w j) = P.coroot ((P.weylGroupToPerm w⁻¹).symm j)
    rw [map_inv]
    rfl
  have hneg : F (P.reflectionPerm i i) = -F i := by
    have he : P.coroot (P.reflectionPerm i i) = -P.coroot i :=
      (P.coroot_reflectionPerm i i).trans (P.coreflection_apply_self i)
    rw [hvalue, hvalue, he, map_neg, map_neg, Complex.neg_im]
  rw [hneg] at hle
  have hnonneg : 0 ≤ F i := by linarith
  exact (hvalue i) ▸ hnonneg

end Langlands.RealCoveringGroups
