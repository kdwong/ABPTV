import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.CartanRefinement

/-! # Weight vectors in a minimal nilradical from Cartan refinement -/

noncomputable section

open LieAlgebra LieModule Module

namespace Langlands.HarishChandra.Jacquet

variable {s g u I : Type*} [LieRing s] [LieAlgebra ℂ s] [FiniteDimensional ℂ s] [IsKilling ℂ s]
  [LieRing g] [LieAlgebra ℂ g] [LieRing u] [LieAlgebra ℂ u]
  {j : s →ₗ⁅ℂ⁆ g} {t : LieSubalgebra ℂ s} [t.IsCartanSubalgebra]
  {H : t} {i : u →ₗ⁅ℂ⁆ g} {B : I → t} (h : IsCartanRefinement j t H i B)

include h
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1600000 in
/-- The minimal nilradical is spanned by simultaneous ordinary weight vectors.

Blueprint: harish_chandra.cartan_weight_span
-/
theorem IsCartanRefinement.weight_span :
    Submodule.span ℂ (Set.range i) =
      Submodule.span ℂ {X | X ∈ Set.range i ∧ X ≠ 0 ∧
        ∃ α : I → ℂ, ∀ y, ⁅j (B y),X⁆ = α y • X} := by
  let V : LieSubmodule ℂ t s :=
    { toSubmodule := (LinearMap.range i.toLinearMap).comap j.toLinearMap
      lie_mem := fun {X Y} hY ↦ by
        obtain ⟨U,hu⟩ := hY
        change i U = j Y at hu
        obtain ⟨W,hw⟩ := h.stable X U
        refine ⟨W,?_⟩
        change i W = j ⁅(X : s),Y⁆
        rw [j.map_lie,← hu,hw] }
  let N := {X | X ∈ Set.range i ∧ X ≠ 0 ∧
    ∃ α : I → ℂ, ∀ y, ⁅j (B y),X⁆ = α y • X}
  have hV : V.toSubmodule ≤ (Submodule.span ℂ N).comap j.toLinearMap := by
    have he := congrArg LieSubmodule.toSubmodule (LieModule.eq_iSup_inf_genWeightSpace ℂ t s V)
    rw [LieSubmodule.iSup_toSubmodule] at he
    rw [he]
    refine iSup_le fun α X hX ↦ ?_
    change j X ∈ Submodule.span ℂ N
    by_cases hz : j X = 0
    · rw [hz]
      exact Submodule.zero_mem _
    refine Submodule.subset_span ⟨hX.1,hz,fun y ↦ α (B y),fun y ↦ ?_⟩
    have hα : X ∈ rootSpace t (α : t → ℂ) := hX.2
    rw [← j.map_lie]
    exact (congrArg j (IsKilling.lie_eq_smul_of_mem_rootSpace hα (B y))).trans (map_smul _ _ _)
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono (fun _ h ↦ h.1))
  rintro _ ⟨Y,rfl⟩
  obtain ⟨X,hX⟩ := h.positive Y
  rw [← hX]
  exact hV (show X.val ∈ V.toSubmodule from ⟨Y,hX.symm⟩)

/-- A finite independent spanning family, allowing an empty nilradical.

Blueprint: harish_chandra.cartan_weight_span
-/
theorem IsCartanRefinement.weight_family [FiniteDimensional ℂ g] :
    ∃ (n : ℕ) (T : Fin n → g) (α : Fin n → I → ℂ),
      Submodule.span ℂ (Set.range i) = Submodule.span ℂ (Set.range T) ∧
      LinearIndependent ℂ T ∧ ∀ k y, ⁅j (B y),T k⁆ = α k y • T k := by
  let N := {X | X ∈ Set.range i ∧ X ≠ 0 ∧
    ∃ α : I → ℂ, ∀ y, ⁅j (B y),X⁆ = α y • X}
  obtain ⟨T,hT,he,hi⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ N
  choose α hα using fun k ↦ (hT k).2.2
  exact ⟨_,T,α,h.weight_span.trans he.symm,hi,hα⟩

end Langlands.HarishChandra.Jacquet
