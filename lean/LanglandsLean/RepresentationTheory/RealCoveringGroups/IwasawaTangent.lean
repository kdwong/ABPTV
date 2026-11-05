import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRootSpan

/-!
# The tangent complement in the split Iwasawa decomposition

The home node is `unitary_shimura.smooth_cover_product_factors`, in
`RepresentationTheory.RealCoveringGroups`.
-/

noncomputable section

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

set_option maxHeartbeats 1200000 in
/-- The split Cartan and the positive root spaces for a regular Cartan element
form a complement to the fixed subalgebra of the Cartan involution.

Blueprint: unitary_shimura.smooth_cover_product_factors
-/
theorem isCompl_cartan_sup_positiveRootSpaces_fixed
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (H : a) (hH : ∀ α : a.root, (α.1 : a → ℝ) H ≠ 0)
    (θ : L ≃ₗ⁅ℝ⁆ L) (hinv : ∀ x : L, θ (θ x) = x)
    (ha : ∀ x : a, θ (x : L) = -(x : L)) :
    IsCompl (a.toSubmodule ⊔ (⨆ α : {α : a.root // 0 < (α.1 : a → ℝ) H},
      (rootSpace a (α.1.1 : a → ℝ)).toSubmodule)) (fixedLieSubalgebra θ).toSubmodule := by
  classical
  let U (χ : a → ℝ) := (rootSpace a χ).toSubmodule
  let P := {χ : a → ℝ | 0 < χ H}
  let M := {χ : a → ℝ | χ H ≤ 0}
  let Up := ⨆ χ ∈ P, U χ
  let Um := ⨆ χ ∈ M, U χ
  let S := a.toSubmodule ⊔ Up
  let F := (fixedLieSubalgebra θ).toSubmodule
  have hneg (χ : a → ℝ) {x : L} (hx : x ∈ U χ) : θ x ∈ U (-χ) := by
    apply (Langlands.RootData.mem_lieRootSpace_iff a (-χ) (θ x)).mpr
    intro h
    have he := (Langlands.RootData.mem_lieRootSpace_iff a χ x).mp hx h
    calc
      ⁅(h : L), θ x⁆ = θ ⁅-(h : L), x⁆ := by
        rw [θ.map_lie, map_neg, ha, neg_neg]
      _ = θ ((-χ h) • x) := by rw [neg_lie, he, neg_smul]
      _ = (-χ) h • θ x := by rw [map_smul]; rfl
  have hpos (χ : a → ℝ) (hχ : χ ∈ P) : U χ ≤ Up := le_iSup₂ (f := fun χ (_ : χ ∈ P) ↦ U χ) χ hχ
  have hnonpos (χ : a → ℝ) (hχ : χ ∈ M) : U χ ≤ Um :=
    le_iSup₂ (f := fun χ (_ : χ ∈ M) ↦ U χ) χ hχ
  have haU : a.toSubmodule = U 0 := by
    change a.toSubmodule = (rootSpace a 0).toSubmodule
    rw [rootSpace_zero_eq]
    rfl
  have haM : a.toSubmodule ≤ Um := haU ▸ hnonpos 0 (by change (0 : ℝ) ≤ 0; exact le_rfl)
  have hd : Disjoint Up Um :=
    (LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace ℝ a L)).disjoint_biSup_biSup
      (Set.disjoint_left.mpr fun χ hp hm ↦ (not_lt_of_ge (show χ H ≤ 0 from hm)) hp)
  have ht : S ≤ Um.comap θ.toLinearMap := by
    refine sup_le (fun x hx ↦ ?_) (iSup₂_le fun χ hχ x hx ↦ ?_)
    · change θ x ∈ Um
      rw [ha ⟨x, hx⟩]
      exact Um.neg_mem (haM hx)
    · apply hnonpos (-χ) _ (hneg χ hx)
      change -χ H ≤ 0
      exact neg_nonpos.mpr (le_of_lt hχ)
  have hcompl : IsCompl S F := by
    refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr (top_unique ?_)⟩
    · intro x hx hf
      have hfix : θ x = x := (mem_fixedLieSubalgebra θ x).mp hf
      have hm : x ∈ Um := hfix ▸ ht hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
      have hzm : z ∈ Um := by
        simpa only [add_sub_cancel_left] using Um.sub_mem hm (haM hy)
      have hz0 := Submodule.disjoint_def.mp hd z hz hzm
      subst z
      rw [add_zero] at hfix ⊢
      have hny : θ y = -y := ha ⟨y, hy⟩
      have hy0 : (2 : ℝ) • y = 0 := by
        rw [two_smul]
        calc
          y + y = y + (-y) := congrArg (y + ·) (hfix.symm.trans hny)
          _ = 0 := add_neg_cancel y
      exact (smul_eq_zero.mp hy0).resolve_left (by norm_num)
    · rw [← LieSubmodule.top_toSubmodule (L := a), ← iSup_genWeightSpace_eq_top' ℝ a L,
        LieSubmodule.iSup_toSubmodule]
      refine iSup_le fun α x hx ↦ ?_
      change x ∈ U (α : a → ℝ) at hx
      by_cases hz : (α : a → ℝ) = 0
      · rw [hz, ← haU] at hx
        exact (show S ≤ S ⊔ F from le_sup_left) ((show a.toSubmodule ≤ S from le_sup_left) hx)
      · let β : a.root := ⟨α, by
          simpa only [LieSubalgebra.root, Finset.mem_filter, Finset.mem_univ, true_and] using
            (show α.IsNonZero from hz)⟩
        rcases lt_or_gt_of_ne (hH β) with hlt | hgt
        · have hn : -(α : a → ℝ) ∈ P := by
            change 0 < -α H
            exact neg_pos.mpr hlt
          have hs : -θ x ∈ S :=
            S.neg_mem ((show Up ≤ S from le_sup_right) (hpos _ hn (hneg _ hx)))
          have hf : x + θ x ∈ F := (mem_fixedLieSubalgebra θ _).mpr (by
            rw [map_add, hinv, add_comm])
          exact Submodule.mem_sup.mpr ⟨-θ x, hs, x + θ x, hf, by abel⟩
        · exact (show S ≤ S ⊔ F from le_sup_left)
            ((show Up ≤ S from le_sup_right) (hpos _ hgt hx))
  have hUp : (⨆ α : {α : a.root // 0 < (α.1 : a → ℝ) H}, U (α.1.1 : a → ℝ)) = Up := by
    apply le_antisymm
    · exact iSup_le fun α ↦ hpos _ α.2
    · refine iSup₂_le fun χ hχ ↦ ?_
      by_cases hb : rootSpace a χ = ⊥
      · change (rootSpace a χ).toSubmodule ≤ _
        rw [hb, LieSubmodule.bot_toSubmodule]
        exact bot_le
      · let α : Weight ℝ a L := ⟨χ, hb⟩
        have hα : α.IsNonZero := by
          intro he
          have hc := congrFun ((Weight.coe_eq_zero_iff α).mpr he) H
          change α H = 0 at hc
          change 0 < α H at hχ
          exact (ne_of_gt hχ) hc
        let β : a.root := ⟨α, by simpa [LieSubalgebra.root] using hα⟩
        exact le_iSup (fun β : {α : a.root // 0 < (α.1 : a → ℝ) H} ↦ U (β.1.1 : a → ℝ)) ⟨β, hχ⟩
  change IsCompl (a.toSubmodule ⊔ (⨆ α : {α : a.root // 0 < (α.1 : a → ℝ) H},
    U (α.1.1 : a → ℝ))) F
  rw [hUp]
  exact hcompl

end Langlands.RealCoveringGroups
