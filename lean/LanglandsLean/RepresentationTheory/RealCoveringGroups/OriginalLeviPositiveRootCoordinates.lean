import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviCartanRoots

/-! # Positive roots in the common inducing coordinates -/

noncomputable section

open LieAlgebra LieModule
open scoped Classical

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- In the common inducing coordinates, the Levi positive roots are the
retained ambient positive roots.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem imaginaryLevi_positiveRoots_in_cartanCoordinates
    {L J A : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
    [LieRing J] [LieAlgebra ℝ J] [FiniteDimensional ℝ J]
    [AddCommGroup A] [Module ℝ A]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (ν : a →ₗ[ℝ] ℂ) (d : J →ₗ⁅ℝ⁆ L) (hdi : Function.Injective d)
    (hd : d.toLinearMap.range = (imaginaryParameterCentralizer a ν).toSubmodule)
    (b : LieSubalgebra ℝ J) [b.IsCartanSubalgebra] [IsTriangularizable ℝ b J]
    (e : b ≃ₗ⁅ℝ⁆ a) (he : ∀ x : b, d (x : J) = (e x : L))
    (c : a ≃ₗ[ℝ] A) (H : a) :
    let cJ := e.toLinearEquiv.trans c
    (Finset.univ.filter (fun β : b.root ↦ 0 < β.1 (e.symm H))).image
      (fun β ↦ (β.1 : b →ₗ[ℝ] ℝ).comp cJ.symm.toLinearMap) =
    (Finset.univ.filter (fun α : a.root ↦ 0 < α.1 H ∧ (ν (IsKilling.coroot α.1)).im = 0)).image
      (fun α ↦ (α.1 : a →ₗ[ℝ] ℝ).comp c.symm.toLinearMap) := by
  classical
  intro cJ
  obtain ⟨r, hr, _⟩ := exists_rootEquiv_imaginaryParameterLevi a ν d hdi hd b e he
  have hpos (i : {α : a.root // (ν (IsKilling.coroot α.1)).im = 0}) :
      (r i).1 (e.symm H) = i.1.1 H :=
    (hr i _).trans (congrArg i.1.1 (e.apply_symm_apply H))
  have hform (i : {α : a.root // (ν (IsKilling.coroot α.1)).im = 0}) :
      ((r i).1 : b →ₗ[ℝ] ℝ).comp cJ.symm.toLinearMap =
        (i.1.1 : a →ₗ[ℝ] ℝ).comp c.symm.toLinearMap := by
    ext x
    change (r i).1 (e.symm (c.symm x)) = i.1.1 (c.symm x)
    rw [hr, e.apply_symm_apply]
  apply Finset.ext
  intro f
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨β, hp, hf⟩
    let i := r.symm β
    have hi : r i = β := r.apply_symm_apply β
    refine ⟨i.1, ⟨?_, i.2⟩, ?_⟩
    · rw [← hpos i, hi]
      exact hp
    · rw [← hform i, hi]
      exact hf
  · rintro ⟨α, ⟨hp, hα⟩, hf⟩
    let i : {α : a.root // (ν (IsKilling.coroot α.1)).im = 0} := ⟨α, hα⟩
    exact ⟨r i, (hpos i).symm ▸ hp, (hform i).trans hf⟩

end Langlands.RealCoveringGroups
