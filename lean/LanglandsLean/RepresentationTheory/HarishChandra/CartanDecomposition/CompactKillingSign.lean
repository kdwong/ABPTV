import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.RealTraceComplex
import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.CompactPositive
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.ChangeCompactDirections
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Lie.Killing

/-! # The compact sign of the Killing form -/

noncomputable section

open Langlands.RealCoveringGroups Module LieAlgebra
open scoped InnerProductSpace

namespace Langlands.HarishChandra

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- In an orthonormal basis the trace is the negative sum of the squared lengths.

Blueprint: harish_chandra.compact_killing_sign
-/
theorem Casimir.skew_square_trace {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (B : InnerProductSpace.Core ℝ V) (S : End ℝ V)
    (hs : ∀ x y, B.inner x (S y) = -B.inner (S x) y) :
    LinearMap.trace ℝ V (S * S) ≤ 0 := by
  let : InnerProductSpace.Core ℝ V := B
  let := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ) (F := V)
  let := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ V)
  let b := stdOrthonormalBasis ℝ V
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis,Matrix.trace]
  refine Finset.sum_nonpos fun j _ ↦ ?_
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply,b.coe_toBasis_repr_apply,b.repr_apply_apply]
  change B.inner (b j) (S (S (b j))) ≤ 0
  rw [hs]
  exact neg_nonpos.mpr (B.re_inner_nonneg _)

namespace Jacquet

variable {K J g : Type*} [Group K] [Fintype J] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} {Z : J → P.group.Lie}

set_option maxHeartbeats 1800000 in
/-- The compact sign needs neither a faithful adjoint action nor a connected compact group.

Blueprint: harish_chandra.compact_killing_sign
-/
theorem CompactRealForm.killing_nonpositive (M : CompactRealForm P.group Z)
    {X : g} (hx : X ∈ Submodule.span ℝ (Set.range fun j ↦ P.embedding (Z j))) :
    (killingForm ℂ g X X).re ≤ 0 := by
  have := P.finite
  have : Module.Finite ℝ g := Module.Finite.trans ℂ g
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
  let Y := ∑ j, c j • Z j
  have hy : Y ∈ Submodule.span ℝ (Set.range Z) :=
    (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨c,rfl⟩
  have he : P.embedding Y = X := by
    unfold Y
    rw [map_sum]
    simpa only [← Complex.coe_smul,map_smul] using hc
  let F : Option J → P.group.Lie := fun i ↦ i.elim Y Z
  have hf : ∀ i, F i ∈ Submodule.span ℝ (Set.range Z) := by
    rintro (_|i)
    · exact hy
    exact Submodule.subset_span (Set.mem_range_self i)
  let N := M.changeDirections F hf (fun j ↦ Submodule.subset_span ⟨some j,rfl⟩)
  obtain ⟨B,_,hB⟩ := N.skew_transposes P.rational
  have hD : compactDifferential P.rational (F none) = ad ℂ g X := by
    rw [← he]
    exact P.group.differential_unique (compactDifferential_spec P.rational _) (P.differential Y)
  have hb := hB none
  rw [hD] at hb
  have ht := Casimir.skew_square_trace B _ hb
  rw [Casimir.dual_square_trace] at ht
  let T := ad ℂ g X
  change LinearMap.trace ℝ g ((T * T).restrictScalars ℝ) ≤ 0 at ht
  rw [Casimir.real_trace_complex] at ht
  change (LinearMap.trace ℂ g (T * T)).re ≤ 0
  exact nonpos_of_mul_nonpos_right ht zero_lt_two

end Jacquet
end Langlands.HarishChandra
