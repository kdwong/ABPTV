import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.ChangeCompactDirections
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.HarishChandraModules

/-! # Lifting real directions to the compact Lie algebra -/

noncomputable section

open Langlands.RealCoveringGroups Module
open scoped Classical

namespace Langlands.HarishChandra.Jacquet

variable {K g J I : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} [Fintype J] {z : J → P.group.Lie}
  (M : CompactRealForm P.group z) [Fintype I]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1350000 in
/-- The lifted directions determine the same compact real group after any positive common scaling.

Blueprint: harish_chandra.lift_compact_basis
-/
theorem CompactRealForm.lift_compact_basis (Z : I → g)
    (h : Submodule.span ℝ (Set.range Z) =
      Submodule.span ℝ (Set.range fun j ↦ P.embedding (z j))) :
    ∃ u : I → P.group.Lie, (∀ i, P.embedding (u i) = Z i) ∧
      ∀ t : ℝ, 0 < t → ∃ N : CompactRealForm P.group (fun i ↦ t • u i),
        Set.range N.a = Set.range M.a := by
  let E := P.embedding.toLinearMap.restrictScalars ℝ
  let U := Submodule.span ℝ (Set.range z)
  have he : U.map E = Submodule.span ℝ (Set.range Z) := by
    rw [h]
    unfold U
    rw [Submodule.map_span,← Set.range_comp]
    rfl
  have hx (i) : Z i ∈ U.map E := by
    rw [he]
    exact Submodule.subset_span (Set.mem_range_self i)
  choose u hu hy using fun i ↦ (Submodule.mem_map.mp (hx i))
  refine ⟨u,hy,fun t ht ↦ ?_⟩
  have ht' (i) : t • u i ∈ U := U.smul_mem _ (hu i)
  have hl : U ≤ (Submodule.span ℂ (Set.range fun i ↦ t • u i)).restrictScalars ℝ := by
    let V := (Submodule.span ℂ (Set.range fun i ↦ t • u i)).restrictScalars ℝ
    have hh : U.map E ≤ V.map E := by
      rw [he]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i,rfl⟩
      exact ⟨u i,(V.smul_mem_iff ht.ne').mp
        (Submodule.subset_span (Set.mem_range_self i)),hy i⟩
    intro v hv
    obtain ⟨w,hw,he⟩ := hh (show E v ∈ U.map E from ⟨v,hv,rfl⟩)
    exact P.injective (show P.embedding w = P.embedding v from he) ▸ hw
  exact ⟨M.changeDirections _ ht' (fun j ↦ hl (Submodule.subset_span (Set.mem_range_self j))),rfl⟩

/-- The same orthogonal matrices act after a common real scaling.

Blueprint: harish_chandra.lift_compact_basis
-/
theorem CompactRealForm.scaled_orthogonal (u : I → P.group.Lie) (Z : I → g)
    (hZ : ∀ i, P.embedding (u i) = Z i) (t : ℝ) (k : K)
    (ho : ∃ c : I → I → ℂ, (∀ j l, (∑ i, c i j * c i l) = if j = l then 1 else 0) ∧
      ∀ i, P.adjoint k (Z i) = ∑ j, c i j • Z j) :
    ∃ c : I → I → ℂ, (∀ j l, (∑ i, c i j * c i l) = if j = l then 1 else 0) ∧
      ∀ i, P.adjoint k (P.embedding (t • u i)) = ∑ j, c i j • P.embedding (t • u j) := by
  obtain ⟨c,hc,he⟩ := ho
  refine ⟨c,hc,fun i ↦ ?_⟩
  simp only [← Complex.coe_smul,map_smul,hZ,he,Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _

end Langlands.HarishChandra.Jacquet
