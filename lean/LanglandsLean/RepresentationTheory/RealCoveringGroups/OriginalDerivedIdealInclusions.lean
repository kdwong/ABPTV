import LanglandsLean.RepresentationTheory.RealCoveringGroups.ReductiveRootNormalization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AmbientRootNormalization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexCartanRootSpaces

/-!
# Original derived ideals as ambient ideals

Home node: unitary_shimura.original_derived_ideal_inclusions.
The bridge uses the actual image subspace under the original inclusion.
Draft: verification is deferred until all remaining proofs are written.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open LieAlgebra LieModule
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [HasCentralRadical ℝ L]

/-- The actual image of an original derived ideal is an ambient ideal,
with its canonical original inclusion equivalence and complexified formula.

Blueprint: unitary_shimura.original_derived_ideal_inclusions
-/
theorem exists_ambient_ideal_of_derived_ideal
    (I : LieIdeal ℝ (derivedSeries ℝ L 1)) :
    ∃ (Q : LieIdeal ℝ L) (e : I ≃ₗ⁅ℝ⁆ Q),
      Q.toSubmodule = I.toSubmodule.map (derivedSeries ℝ L 1).incl.toLinearMap ∧
      (∀ X : I, (e X : L) = ((X : derivedSeries ℝ L 1) : L)) ∧
      ∀ X : ℂ ⊗[ℝ] I,
        Q.incl.toLinearMap.baseChange ℂ (complexificationLieEquiv e X) =
          (derivedSeries ℝ L 1).incl.toLinearMap.baseChange ℂ
            (I.incl.toLinearMap.baseChange ℂ X) := by
  let D := derivedSeries ℝ L 1
  let Q : LieIdeal ℝ L :=
    { I.toSubmodule.map D.incl.toLinearMap with
      lie_mem := by
        rintro X _ ⟨Y, hY, rfl⟩
        have htop : X ∈ (center ℝ L).toSubmodule ⊔ D.toSubmodule := by
          rw [center_sup_derived_toSubmodule]
          exact Submodule.mem_top
        obtain ⟨Z, hZ, W, hW, rfl⟩ := Submodule.mem_sup.mp htop
        have hz : ⁅Z, (Y : L)⁆ = 0 := by
          rw [← lie_skew, (mem_maxTrivSubmodule ℝ L L Z).mp hZ (Y : L), neg_zero]
        change ⁅Z + W, (Y : L)⁆ ∈ I.toSubmodule.map D.incl.toLinearMap
        rw [add_lie, hz, zero_add]
        exact ⟨⁅(⟨W, hW⟩ : D), Y⁆, I.lie_mem hY, rfl⟩ }
  let f : I →ₗ⁅ℝ⁆ Q :=
    { toFun := fun X ↦ ⟨(X : D), ⟨X, X.property, rfl⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := fun {_ _} ↦ rfl }
  have hfi : Function.Injective f := by
    intro X Y h
    have he : ((X : D) : L) = ((Y : D) : L) :=
      congrArg (fun Z : Q ↦ (Z : L)) h
    exact Subtype.ext (Subtype.ext he)
  have hfs : Function.Surjective f := by
    rintro ⟨X, Y, hY, hYX⟩
    exact ⟨⟨Y, hY⟩, Subtype.ext hYX⟩
  let e := LieEquiv.ofBijective f ⟨hfi, hfs⟩
  refine ⟨Q, e, rfl, fun _ ↦ rfl, ?_⟩
  intro X
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul c X => rfl
  | add X Y hX hY => simp only [map_add, hX, hY]

end Langlands.RealCoveringGroups
