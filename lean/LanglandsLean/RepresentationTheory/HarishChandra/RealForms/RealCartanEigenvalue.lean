import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RootCentralizers

/-! # Reality of the eigenvalues of a split direction -/

noncomputable section

open LieAlgebra LieModule Module

namespace Langlands.HarishChandra.Jacquet

variable {s g : Type*} [LieRing s] [LieAlgebra ℂ s] [FiniteDimensional ℂ s] [IsKilling ℂ s]
  [LieRing g] [LieAlgebra ℂ g] {t : LieSubalgebra ℂ s} [t.IsCartanSubalgebra]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1600000 in
/-- Reality of root values implies reality of every eigenvalue on the ambient algebra.

Blueprint: harish_chandra.real_cartan_eigenvalue
-/
theorem real_cartan_eigenvalue (j : s →ₗ⁅ℂ⁆ g)
    (hj : ∀ X : g, ∃ Y : s, ∀ Z, ⁅X - j Y,j Z⁆ = 0)
    (H : t) (hr : ∀ α : t.root, ∃ r : ℝ, α.val H = (r : ℂ))
    {X : g} (hx : X ≠ 0) {c : ℂ} (he : ⁅j H,X⁆ = c • X) :
    ∃ r : ℝ, c = (r : ℂ) := by
  by_contra! h
  let D := ad ℂ g (j H)
  let E := ⨆ z : ℂ, ⨆ (_ : z ≠ c), D.eigenspace z
  have h₀ : 0 ≠ c := by simpa only [Complex.ofReal_zero] using (h 0).symm
  have hu : (⊤ : LieSubmodule ℂ t s).toSubmodule ≤ E.comap j.toLinearMap := by
    have hv := congrArg LieSubmodule.toSubmodule
      (LieModule.eq_iSup_inf_genWeightSpace ℂ t s ⊤)
    rw [LieSubmodule.iSup_toSubmodule] at hv
    rw [hv]
    refine iSup_le fun α Y hY ↦ ?_
    have hy : Y ∈ rootSpace t (α : t → ℂ) := hY.2
    have ha : α H ≠ c := by
      by_cases hz : α H = 0
      · exact hz.trans_ne h₀
      have hn : α.IsNonZero := fun h' ↦ hz (congrFun h'.eq H)
      obtain ⟨r,hr⟩ := hr ⟨α,by simpa [LieSubalgebra.root] using hn⟩
      exact fun he ↦ h r (he.symm.trans hr)
    change j Y ∈ E
    refine Submodule.mem_iSup_of_mem (α H) (Submodule.mem_iSup_of_mem ha ?_)
    refine End.mem_eigenspace_iff.mpr ?_
    change ⁅j H,j Y⁆ = _
    rw [← j.map_lie]
    exact (congrArg j (IsKilling.lie_eq_smul_of_mem_rootSpace hy H)).trans (map_smul _ _ _)
  obtain ⟨Y,hY⟩ := hj X
  have hh : X - j Y ∈ D.eigenspace 0 := by
    rw [End.mem_eigenspace_iff,zero_smul]
    change ⁅j H,X-j Y⁆ = 0
    rw [← lie_skew,hY,neg_zero]
  have ht : X ∈ E := by
    have hv : X - j Y ∈ E := Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem h₀ hh)
    have hw : j Y ∈ E := hu (show Y ∈ (⊤ : LieSubmodule ℂ t s).toSubmodule from trivial)
    simpa only [sub_add_cancel] using E.add_mem hv hw
  exact hx (Submodule.disjoint_def.mp (D.eigenspaces_iSupIndep c) _
    (End.mem_eigenspace_iff.mpr he) ht)

end Langlands.HarishChandra.Jacquet
