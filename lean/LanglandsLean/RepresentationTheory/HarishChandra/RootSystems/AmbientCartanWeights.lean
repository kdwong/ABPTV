import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.CartanWeightSpan

/-! # A simultaneous Cartan weight basis of the ambient Lie algebra -/

noncomputable section


open LieAlgebra LieModule Module

namespace Langlands.HarishChandra.Jacquet

variable {s g : Type*} [LieRing s] [LieAlgebra ℂ s] [FiniteDimensional ℂ s] [IsKilling ℂ s]
  [LieRing g] [LieAlgebra ℂ g]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


set_option maxHeartbeats 1500000 in
/-- The images of the root spaces and their common centralizer span.

Blueprint: harish_chandra.ambient_cartan_weights
-/
theorem ambient_cartan_weights [FiniteDimensional ℂ g] (j : s →ₗ⁅ℂ⁆ g)
    (hj : ∀ X : g, ∃ Y : s, ∀ Z, ⁅X - j Y,j Z⁆ = 0) (t : LieSubalgebra ℂ s)
    [t.IsCartanSubalgebra] :
    ∃ (n : ℕ) (f : Fin n → g) (β : t → Fin n → ℂ),
      Submodule.span ℂ (Set.range f) = ⊤ ∧ LinearIndependent ℂ f ∧
      ∀ (H : t) i, ⁅j H,f i⁆ = β H i • f i := by
  let U := {V : g | ∃ α : t → ℂ, ∀ H : t, ⁅j H,V⁆ = α H • V}
  have hs : Submodule.span ℂ U = ⊤ := by
    have hu : (⊤ : LieSubmodule ℂ t s).toSubmodule ≤ (Submodule.span ℂ U).comap j.toLinearMap := by
      have hv := congrArg LieSubmodule.toSubmodule
        (LieModule.eq_iSup_inf_genWeightSpace ℂ t s ⊤)
      rw [LieSubmodule.iSup_toSubmodule] at hv
      rw [hv]
      refine iSup_le fun α Y hY ↦ ?_
      have hy : Y ∈ rootSpace t (α : t → ℂ) := hY.2
      change j Y ∈ Submodule.span ℂ U
      refine Submodule.subset_span ⟨fun H ↦ α H,fun H ↦ ?_⟩
      rw [← j.map_lie]
      exact (congrArg j (IsKilling.lie_eq_smul_of_mem_rootSpace hy H)).trans (map_smul _ _ _)
    apply top_unique
    intro X _
    obtain ⟨Y,hY⟩ := hj X
    have hv : X - j Y ∈ Submodule.span ℂ U := by
      refine Submodule.subset_span ⟨fun _ ↦ 0,fun H ↦ ?_⟩
      rw [← lie_skew,hY,neg_zero,zero_smul]
    have hw : j Y ∈ Submodule.span ℂ U := hu
      (show Y ∈ (⊤ : LieSubmodule ℂ t s).toSubmodule from trivial)
    simpa only [sub_add_cancel] using Submodule.add_mem _ hv hw
  obtain ⟨f,hf,hf',hi⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ U
  choose α hα using hf
  exact ⟨_,f,fun H k ↦ α k H,hf'.trans hs,hi,fun H k ↦ hα k H⟩

end Langlands.HarishChandra.Jacquet
