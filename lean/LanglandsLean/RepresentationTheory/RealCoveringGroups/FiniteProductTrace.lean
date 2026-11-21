import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic

/-!
# The original finite-product trace and its diagonal maps

The actual identity is the sum of its coordinate inclusions followed by
coordinate projections. Finite additivity and cyclicity of trace give
the sum of the actual coordinate diagonal traces. Identity diagonal maps
therefore give the dimension of the original finite-dimensional product.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open scoped BigOperators

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- The trace on the original finite product is the sum of its actual
coordinate diagonal traces, derived from coordinate inclusion and projection.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem trace_eq_sum_coordinate_traces
    {I : Type*} [Fintype I] [DecidableEq I]
    (M : I → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
    [∀ i, Module.Finite ℂ (M i)] (T : Module.End ℂ (∀ i, M i)) :
    LinearMap.trace ℂ (∀ i, M i) T = ∑ i : I, LinearMap.trace ℂ (M i)
      ((LinearMap.proj i).comp (T.comp (LinearMap.single ℂ M i))) := by
  have hidentity : (∑ i : I, (LinearMap.single ℂ M i).comp (LinearMap.proj i)) =
      (LinearMap.id : Module.End ℂ (∀ i, M i)) := by
    ext v j
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.single_apply,
      LinearMap.proj_apply, LinearMap.id_apply, Finset.sum_apply]
    exact congrArg (fun w : ∀ i, M i ↦ w j) (LinearMap.sum_single_apply v)
  have hdecomp : T = ∑ i : I,
      (T.comp (LinearMap.single ℂ M i)).comp (LinearMap.proj i) := by
    calc
      T = T.comp LinearMap.id := (LinearMap.comp_id T).symm
      _ = T.comp (∑ i : I, (LinearMap.single ℂ M i).comp (LinearMap.proj i)) := by
        rw [hidentity]
      _ = _ := by rw [LinearMap.comp_sum]; simp only [LinearMap.comp_assoc]
  rw [hdecomp, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact LinearMap.trace_comp_comm' (LinearMap.proj i) (T.comp (LinearMap.single ℂ M i))

set_option backward.isDefEq.respectTransparency false in
/-- Identity coordinate diagonal maps make the original product trace
equal to the actual complex dimension of that same original product.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem trace_eq_finrank_of_identity_coordinate_diagonal
    {I : Type*} [Fintype I] [DecidableEq I]
    (M : I → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
    [∀ i, Module.Finite ℂ (M i)] (T : Module.End ℂ (∀ i, M i))
    (hdiag : ∀ i : I, (LinearMap.proj i).comp (T.comp (LinearMap.single ℂ M i)) =
      (LinearMap.id : Module.End ℂ (M i))) :
    LinearMap.trace ℂ (∀ i, M i) T = (Module.finrank ℂ (∀ i, M i) : ℂ) := by
  have hid (i : I) : (LinearMap.proj i).comp
      ((LinearMap.id : Module.End ℂ (∀ i, M i)).comp (LinearMap.single ℂ M i)) =
        (LinearMap.id : Module.End ℂ (M i)) := by
    ext v
    simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.single_apply,
      LinearMap.proj_apply, Pi.single_eq_same]
  calc
    LinearMap.trace ℂ (∀ i, M i) T = ∑ i : I, LinearMap.trace ℂ (M i) LinearMap.id := by
      rw [trace_eq_sum_coordinate_traces, hdiag]
    _ = LinearMap.trace ℂ (∀ i, M i) LinearMap.id := by
      rw [trace_eq_sum_coordinate_traces, hid]
    _ = (Module.finrank ℂ (∀ i, M i) : ℂ) := LinearMap.trace_id

end Langlands.RealCoveringGroups
