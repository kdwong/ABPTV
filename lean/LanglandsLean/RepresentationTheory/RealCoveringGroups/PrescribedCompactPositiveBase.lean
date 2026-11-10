import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRootSystemAndBase
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRootHighestWeight

/-!
# The prescribed positive base and the given highest weight

Home node: unitary_shimura.prescribed_compact_positive_base.
All roots below are the original adjoint Cartan roots. The usual highest
vector is supplied with its weight; subtraction is proved for that weight.
Draft: verification is deferred until all remaining sources are written.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open LieAlgebra LieModule Module

namespace Langlands.RealCoveringGroups

variable {U : Type*} [LieRing U] [LieAlgebra ℂ U] [FiniteDimensional ℂ U]
  (A : LieSubalgebra ℂ U) [A.IsCartanSubalgebra]

private theorem exists_original_root_of_rootSpace_ne_bot
    (χ : Dual ℂ A) (hχ : rootSpace A (χ : A → ℂ) ≠ ⊥) (hzero : χ ≠ 0) :
    ∃ i : A.root, (i.1 : Dual ℂ A) = χ := by
  classical
  let w : Weight ℂ A U := ⟨χ, hχ⟩
  have hw : w.IsNonZero := by
    intro he
    apply hzero
    ext X
    exact congrFun he X
  let i : A.root := ⟨w, by
    simpa only [LieSubalgebra.root, Finset.mem_filter,
      Finset.mem_univ, true_and] using hw⟩
  exact ⟨i, LinearMap.ext fun _ ↦ rfl⟩

/-- Exact height evaluations identify the original prescribed positive
root set, and imply regularity of the same Cartan element.

Blueprint: unitary_shimura.prescribed_compact_positive_base
-/
theorem positive_root_set_eq_of_base_height
    {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (P : RootPairing A.root ℂ M N) (Δ : P.Base) (H₀ : A)
    (hheight : ∀ i : A.root, i.1 H₀ = (Δ.height i : ℂ)) :
    (∀ χ : Dual ℂ A, rootSpace A (χ : A → ℂ) ≠ ⊥ →
      (χ H₀).re = 0 → χ = 0) ∧
    {χ : Dual ℂ A | rootSpace A (χ : A → ℂ) ≠ ⊥ ∧ 0 < (χ H₀).re} =
      Set.range (fun i : {i : A.root // Δ.IsPos i} ↦ (i.1.1 : Dual ℂ A)) := by
  classical
  have hpos (i : A.root) : Δ.IsPos i ↔ 0 < (i.1 H₀).re := by
    rw [hheight i]
    change 0 < Δ.height i ↔ 0 < ((Δ.height i : ℂ).re)
    simp only [Complex.intCast_re, Int.cast_pos]
  constructor
  · intro χ hχ he
    by_contra hn
    obtain ⟨i, rfl⟩ := exists_original_root_of_rootSpace_ne_bot A χ hχ hn
    rw [Weight.toLinear_apply, hheight i, Complex.intCast_re, Int.cast_eq_zero] at he
    exact Δ.height_ne_zero i he
  · ext χ
    constructor
    · rintro ⟨hχ, hp⟩
      have hn : χ ≠ 0 := by
        intro he
        simp only [he, LinearMap.zero_apply, Complex.zero_re, lt_self_iff_false] at hp
      obtain ⟨i, hi⟩ := exists_original_root_of_rootSpace_ne_bot A χ hχ hn
      refine ⟨⟨i, (hpos i).mpr ?_⟩, hi⟩
      simpa only [← hi, Weight.toLinear_apply] using hp
    · rintro ⟨i, rfl⟩
      exact ⟨i.1.1.genWeightSpace_ne_bot, (hpos i.1).mp i.2⟩

/-- The positive root subalgebra is exactly the sum of the root spaces
of the prescribed positive roots, retaining their original functionals.

Blueprint: unitary_shimura.prescribed_compact_positive_base
-/
theorem positiveRootSubalgebra_eq_sum_of_base_height
    {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (P : RootPairing A.root ℂ M N) (Δ : P.Base) (H₀ : A)
    (hheight : ∀ i : A.root, i.1 H₀ = (Δ.height i : ℂ)) :
    (positiveRootSubalgebra A H₀).toSubmodule =
      ⨆ i : {i : A.root // Δ.IsPos i},
        (rootSpace A (i.1.1 : A → ℂ)).toSubmodule := by
  classical
  obtain ⟨_, hset⟩ := positive_root_set_eq_of_base_height A P Δ H₀ hheight
  change (⨆ χ : Dual ℂ A, ⨆ (_ : 0 < (χ H₀).re),
    rootSpace A (χ : A → ℂ)).toSubmodule = _
  simp only [LieSubmodule.iSup_toSubmodule]
  apply le_antisymm
  · refine iSup_le fun χ ↦ iSup_le fun hp ↦ ?_
    by_cases hz : rootSpace A (χ : A → ℂ) = ⊥
    · simp only [hz, LieSubmodule.bot_toSubmodule, bot_le]
    · have hm : χ ∈ Set.range
          (fun i : {i : A.root // Δ.IsPos i} ↦ (i.1.1 : Dual ℂ A)) :=
        hset ▸ (show χ ∈ {χ : Dual ℂ A |
          rootSpace A (χ : A → ℂ) ≠ ⊥ ∧ 0 < (χ H₀).re} from ⟨hz, hp⟩)
      obtain ⟨i, rfl⟩ := hm
      exact le_iSup_of_le i le_rfl
  · refine iSup_le fun i ↦ ?_
    have hi : (i.1.1 : Dual ℂ A) ∈ {χ : Dual ℂ A |
        rootSpace A (χ : A → ℂ) ≠ ⊥ ∧ 0 < (χ H₀).re} :=
      hset.symm ▸ (show (i.1.1 : Dual ℂ A) ∈ Set.range
        (fun i : {i : A.root // Δ.IsPos i} ↦ (i.1.1 : Dual ℂ A)) from ⟨i, rfl⟩)
    exact le_iSup_of_le (i.1.1 : Dual ℂ A) (le_iSup_of_le hi.2 le_rfl)

/-- The given usual highest-weight vector has subtraction by the
prescribed positive roots; no subtraction property is assumed.

Blueprint: unitary_shimura.prescribed_compact_positive_base
-/
theorem IsHighestWeightVector.sub_weight_mem_closure_of_base_height
    {V M N : Type*} [AddCommGroup V] [Module ℂ V]
    [LieRingModule U V] [LieModule ℂ U V] [LieModule.IsIrreducible ℂ U V]
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (P : RootPairing A.root ℂ M N) (Δ : P.Base) (H₀ : A)
    (hheight : ∀ i : A.root, i.1 H₀ = (Δ.height i : ℂ))
    (hroot : ∀ χ : A → ℂ, rootSpace A χ = weightSpace U χ)
    (hneg : ∀ χ : A → ℂ, rootSpace A χ ≠ ⊥ → rootSpace A (-χ) ≠ ⊥)
    (highest : Dual ℂ A) (v : V)
    (hv : IsHighestWeightVector A (positiveRootSubalgebra A H₀) highest v)
    (ξ : Dual ℂ A) (hξ : weightSpace V (ξ : A → ℂ) ≠ ⊥) :
    highest - ξ ∈ AddSubmonoid.closure
      (Set.range fun i : {i : A.root // Δ.IsPos i} ↦ (i.1.1 : Dual ℂ A)) := by
  classical
  obtain ⟨hreg, hset⟩ := positive_root_set_eq_of_base_height A P Δ H₀ hheight
  let J := {i : A.root // Δ.IsPos i}
  let α : J → Dual ℂ A := fun i ↦ i.1.1
  have hn : (positiveRootSubalgebra A (-H₀)).toSubmodule ≤
      ⨆ i : J, (weightSpace U (fun H : A ↦ -(α i H))).toSubmodule := by
    change (⨆ χ : Dual ℂ A, ⨆ (_ : 0 < (χ (-H₀)).re),
      rootSpace A (χ : A → ℂ)).toSubmodule ≤ _
    simp only [LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun χ ↦ iSup_le fun hp ↦ ?_
    by_cases hz : rootSpace A (χ : A → ℂ) = ⊥
    · simp only [hz, LieSubmodule.bot_toSubmodule, bot_le]
    · have hm : -χ ∈ {χ : Dual ℂ A |
          rootSpace A (χ : A → ℂ) ≠ ⊥ ∧ 0 < (χ H₀).re} :=
        ⟨hneg χ hz, by simpa only [map_neg, LinearMap.neg_apply] using hp⟩
      obtain ⟨i, hi⟩ := hset ▸ hm
      apply le_iSup_of_le i
      have he : (fun H : A ↦ -(α i H)) = (χ : A → ℂ) := by
        funext H
        have hh := LinearMap.congr_fun hi H
        change α i H = -(χ H) at hh
        rw [hh, neg_neg]
      rw [he, ← hroot χ]
  exact IsHighestWeightVector.sub_weight_mem_closure A
    (positiveRootSubalgebra A (-H₀)) (positiveRootSubalgebra A H₀)
    (nonnegativeRootSubalgebra A H₀)
    (negative_sup_nonnegative_rootSubalgebra_eq_top A H₀)
    (nonnegative_rootSubalgebra_eq_cartan_sup_positive A H₀ hreg)
    α hn highest v hv ξ hξ

end Langlands.RealCoveringGroups
