import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Algebra.Module.Submodule.RestrictScalars

/-!
# Semisimplicity of finite-dimensional adjoint-stable actions

Every original invariant subspace has its ordinary Hermitian orthogonal
complement as a submodule for the same original operator algebra.
Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open scoped InnerProductSpace

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- Closure of the original operator algebra under the Hermitian adjoint
gives semisimplicity on the original finite-dimensional complex space.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem isSemisimpleModule_of_adjoint_closed
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (A : Subalgebra ℂ (Module.End ℂ V))
    (hadj : ∀ a : A, a.val.adjoint ∈ A) : IsSemisimpleModule A V := by
  let : CompleteSpace V := FiniteDimensional.complete ℂ V
  refine (isSemisimpleModule_iff A V).2 ⟨?_⟩
  intro P
  let U := P.restrictScalars ℂ
  let Q : Submodule A V := {
    carrier := Uᗮ
    zero_mem' := Uᗮ.zero_mem
    add_mem' := fun hx hy ↦ Uᗮ.add_mem hx hy
    smul_mem' := fun a v hv ↦ by
      apply (U.mem_orthogonal _).mpr
      intro u hu
      have hau : a.val.adjoint u ∈ U := P.smul_mem ⟨a.val.adjoint, hadj a⟩ hu
      have hz := (U.mem_orthogonal v).mp hv (a.val.adjoint u) hau
      change inner ℂ u (a.val v) = 0
      rw [← LinearMap.adjoint_inner_left a.val v u]
      exact hz }
  refine ⟨Q, (Submodule.isCompl_restrictScalars_iff (S := ℂ)).mp ?_⟩
  change IsCompl U Uᗮ
  exact U.isCompl_orthogonal

end Langlands.RealCoveringGroups
