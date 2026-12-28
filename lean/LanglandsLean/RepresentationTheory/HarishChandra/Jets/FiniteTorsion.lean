import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.JacquetTorsion
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! # Finite-dimensional spaces of functionals of bounded order -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Jacquet

private theorem finite_of_kernel {U Z L : Type*}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup Z] [Module ℂ Z]
    [AddCommGroup L] [Module ℂ L] (V W : Submodule ℂ U) (T : V →ₗ[ℂ] (Z →ₗ[ℂ] L))
    (hz : Module.Finite ℂ Z) (hl : Module.Finite ℂ L) (hw : Module.Finite ℂ W)
    (hk : ∀ v : V, T v = 0 → v.val ∈ W) : Module.Finite ℂ V := by
  let j : LinearMap.ker T →ₗ[ℂ] W :=
    { toFun := fun f ↦ ⟨f.val.val,hk _ f.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have : Module.Finite ℂ (LinearMap.ker T) := Module.Finite.of_injective j
    fun _ _ he ↦ by
      have he' := congrArg Subtype.val he
      exact Subtype.ext (Subtype.ext he')
  have : Module.Finite ℂ (V ⧸ LinearMap.ker T) :=
    LinearEquiv.finiteDimensional T.quotKerEquivRange.symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker T)

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  (N : Set (End ℂ V)) [hspan : Module.Finite ℂ (Submodule.span ℂ N)] [hquot : Module.Finite ℂ (V ⧸ power N 1)]

omit [Module.Finite ℂ (Submodule.span ℂ N)] [Module.Finite ℂ (V ⧸ power N 1)] in
private theorem compose_mem {k : ℕ} (f : (power N (k+1)).dualAnnihilator)
    (Y : Submodule.span ℂ N) : f.val.comp Y.val ∈ (power N k).dualAnnihilator := by
  refine ((power N k).mem_dualAnnihilator _).mpr fun v hv ↦ ?_
  apply ((power N (k+1)).mem_dualAnnihilator _).mp f.property
  change Y.val v ∈ power N (k+1)
  generalize hy : Y.val = Z
  have hz : Z ∈ Submodule.span ℂ N := hy ▸ Y.property
  clear hy
  induction hz using Submodule.span_induction with
  | mem _ h => exact apply_mem h hv
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
  | smul c _ _ ha => exact Submodule.smul_mem _ c ha

set_option maxHeartbeats 300000 in
/-- Finite dimensionality of first coinvariants and of the space
of root operators suffices in all orders.

Blueprint: harish_chandra.finite_torsion
-/
theorem finite_torsion (k : ℕ) : Module.Finite ℂ (power N k).dualAnnihilator := by
  have h₁ : Module.Finite ℂ (power N 1).dualAnnihilator :=
    Submodule.finite_dualAnnihilator_iff.mpr inferInstance
  induction k with
  | zero => rw [power,Submodule.dualAnnihilator_top]; infer_instance
  | succ k ih =>
    let T : (power N (k+1)).dualAnnihilator →ₗ[ℂ]
        (Submodule.span ℂ N →ₗ[ℂ] (power N k).dualAnnihilator) :=
      { toFun := fun f ↦
          { toFun := fun Y ↦ ⟨f.val.comp Y.val,compose_mem N f Y⟩
            map_add' := fun X Y ↦ Subtype.ext (LinearMap.ext fun v ↦ map_add f.val (X.val v) (Y.val v))
            map_smul' := fun c Y ↦ Subtype.ext (LinearMap.ext fun v ↦ map_smul f.val c (Y.val v)) }
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ rfl)
        map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ rfl) }
    refine finite_of_kernel (U := Dual ℂ V) (Z := Submodule.span ℂ N) (L := (power N k).dualAnnihilator)
      (power N (k+1)).dualAnnihilator (power N 1).dualAnnihilator T hspan ih h₁ ?_
    intro f he
    have h : power N 1 ≤ LinearMap.ker f.val := by
      refine power_le fun Y hY v _ ↦ ?_
      let y : Submodule.span ℂ N := ⟨Y,Submodule.subset_span hY⟩
      exact LinearMap.congr_fun (congrArg Subtype.val (LinearMap.congr_fun he y)) v
    exact ((power N 1).mem_dualAnnihilator _).mpr fun _ hv ↦ h hv

end Langlands.HarishChandra.Jacquet
