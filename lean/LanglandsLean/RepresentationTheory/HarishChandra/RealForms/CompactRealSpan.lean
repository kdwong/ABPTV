import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.RealTangentConjugation
import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.RealLinearSum

/-! # The embedded real compact subspace -/

noncomputable section

open Langlands.RealCoveringGroups Module

namespace Langlands.HarishChandra.Jacquet

variable {K J g : Type*} [Group K] [Fintype J] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} {Z : J → P.group.Lie}
  (M : CompactRealForm P.group Z)
  (hz : ∀ x, P.embedding x ∈ Submodule.span ℂ (Set.range fun j ↦ P.embedding (Z j)))

include hz

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1050000 in
/-- Every component of the compact real group preserves the real span.

Blueprint: harish_chandra.compact_real_span
-/
theorem CompactRealForm.adjoint_span (k : M.L) (X : g)
    (hx : X ∈ Submodule.span ℝ (Set.range fun j ↦ P.embedding (Z j))) :
    P.adjoint (M.a k) X ∈ Submodule.span ℝ (Set.range fun j ↦ P.embedding (Z j)) := by
  let U := Submodule.span ℝ (Set.range fun j ↦ P.embedding (Z j))
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,rfl⟩ := hx
    obtain ⟨Y,hy,he⟩ := P.equivariant (M.a k) (Z j)
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hz Y)
    have hY : Y ∈ Submodule.span ℂ (Set.range Z) := by
      refine (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨c,P.injective ?_⟩
      simpa only [map_sum,map_smul] using hc
    obtain ⟨r,hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
      (M.real_conjugate_span hY k j hy)
    rw [← he,← hr,map_sum]
    exact U.sum_mem fun i _ ↦ by
      rw [← Complex.coe_smul,map_smul,Complex.coe_smul]
      exact U.smul_mem _ (Submodule.subset_span (Set.mem_range_self i))
  | zero => rw [map_zero];exact U.zero_mem
  | add x y _ _ h h' => rw [map_add];exact U.add_mem h h'
  | smul c x _ h =>
    rw [← Complex.coe_smul,map_smul,Complex.coe_smul]
    exact U.smul_mem _ h

set_option maxHeartbeats 1200000 in
/-- The compact real algebra is the common fixed space of conjugation and the involution.

Blueprint: harish_chandra.compact_real_span
-/
theorem compact_span_iff (θ : g ≃ₗ⁅ℂ⁆ g) (hf : ∀ X, θ X = X ↔ ∃ Y, P.embedding Y = X)
    {σ : g →ₗ⋆[ℂ] g} (hσ : Function.Involutive σ)
    (hr : ∀ j, σ (P.embedding (Z j)) = P.embedding (Z j)) (X : g) :
    X ∈ Submodule.span ℝ (Set.range fun j ↦ P.embedding (Z j)) ↔ σ X = X ∧ θ X = X := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j,rfl⟩ := hx
      exact ⟨hr j,(hf _).mpr ⟨_,rfl⟩⟩
    | zero => exact ⟨map_zero _,map_zero _⟩
    | add x y _ _ h h' =>
      rw [map_add,map_add,h.1,h.2,h'.1,h'.2]
      exact ⟨rfl,rfl⟩
    | smul c x _ h =>
      rw [← Complex.coe_smul,map_smulₛₗ,Complex.conj_ofReal,h.1,map_smul,h.2]
      exact ⟨rfl,rfl⟩
  rintro ⟨hX,h⟩
  obtain ⟨Y,rfl⟩ := (hf X).mp h
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hz Y)
  obtain ⟨_,_,hu⟩ := real_linear_sum hσ (0 : g →ₗ[ℂ] g)
    (fun _ ↦ ⟨0,by simp⟩) hr hX 0 c (by rw [map_zero,zero_add];exact hc.symm)
  rw [LinearMap.zero_apply,zero_add] at hu
  refine (Submodule.mem_span_range_iff_exists_fun ℝ).mpr ⟨fun j ↦ (c j).re,?_⟩
  simpa only [Complex.coe_smul] using hu.symm

end Langlands.HarishChandra.Jacquet
