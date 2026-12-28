import Mathlib.Algebra.Lie.Weights.Cartan
import Mathlib.Algebra.Lie.Weights.Linear
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Positive root subalgebras and their triangular sums

Home nodes: unitary_shimura.positive_root_subalgebras and
unitary_shimura.root_triangular_decomposition.
Root spaces retain Mathlib's generalized adjoint weight-space definition.
The subalgebras and their triangular vector-space sums are constructed.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  (h : LieSubalgebra ℂ L) [LieRing.IsNilpotent h]

private theorem lie_mem_rootSum
    (s : Set (Module.Dual ℂ h))
    (hs : ∀ a ∈ s, ∀ b ∈ s, a + b ∈ s) {x y : L}
    (hx : x ∈ ⨆ a : Module.Dual ℂ h, ⨆ (_ : a ∈ s), rootSpace h (a : h → ℂ))
    (hy : y ∈ ⨆ a : Module.Dual ℂ h, ⨆ (_ : a ∈ s), rootSpace h (a : h → ℂ)) :
    ⁅x, y⁆ ∈ ⨆ a : Module.Dual ℂ h, ⨆ (_ : a ∈ s), rootSpace h (a : h → ℂ) := by
  induction hx using LieSubmodule.iSup_induction' with
  | zero => simp
  | add _ _ _ _ hu hv => rw [add_lie]; exact add_mem hu hv
  | mem a x hx =>
    by_cases ha : a ∈ s
    · have hxr : x ∈ rootSpace h (a : h → ℂ) := by simpa [ha] using hx
      induction hy using LieSubmodule.iSup_induction' with
      | zero => simp
      | add _ _ _ _ hu hv => rw [lie_add]; exact add_mem hu hv
      | mem b y hy =>
        by_cases hb : b ∈ s
        · have hyr : y ∈ rootSpace h (b : h → ℂ) := by simpa [hb] using hy
          apply LieSubmodule.mem_iSup_of_mem (a + b)
          apply LieSubmodule.mem_iSup_of_mem (hs a ha b hb)
          exact LieAlgebra.lie_mem_genWeightSpace_of_mem_genWeightSpace hxr hyr
        · have hy0 : y = 0 := by simpa [hb] using hy
          simp [hy0]
    · have hx0 : x = 0 := by simpa [ha] using hx
      simp [hx0]

/-- The positive root subalgebra is the sum of the existing root spaces
whose complex-linear weights have positive real evaluation at the given element.

Blueprint: unitary_shimura.positive_root_subalgebras
-/
def positiveRootSubalgebra (H₀ : h) : LieSubalgebra ℂ L where
  toSubmodule := (⨆ a : Module.Dual ℂ h, ⨆ (_ : 0 < (a H₀).re),
    rootSpace h (a : h → ℂ)).toSubmodule
  lie_mem' := by
    intro x y hx hy
    exact lie_mem_rootSum h {a | 0 < (a H₀).re} (by
      intro a ha b hb
      change 0 < (a H₀).re at ha
      change 0 < (b H₀).re at hb
      change 0 < ((a + b) H₀).re
      simpa only [LinearMap.add_apply, Complex.add_re] using add_pos ha hb) hx hy

/-- The nonnegative root subalgebra is the sum of the existing root spaces
whose complex-linear weights have nonnegative real evaluation at the given element.

Blueprint: unitary_shimura.positive_root_subalgebras
-/
def nonnegativeRootSubalgebra (H₀ : h) : LieSubalgebra ℂ L where
  toSubmodule := (⨆ a : Module.Dual ℂ h, ⨆ (_ : 0 ≤ (a H₀).re),
    rootSpace h (a : h → ℂ)).toSubmodule
  lie_mem' := by
    intro x y hx hy
    exact lie_mem_rootSum h {a | 0 ≤ (a H₀).re} (by
      intro a ha b hb
      change 0 ≤ (a H₀).re at ha
      change 0 ≤ (b H₀).re at hb
      change 0 ≤ ((a + b) H₀).re
      simpa only [LinearMap.add_apply, Complex.add_re] using add_nonneg ha hb) hx hy

private theorem positive_toSubmodule (H₀ : h) :
    (positiveRootSubalgebra h H₀).toSubmodule =
      ⨆ a : Module.Dual ℂ h, ⨆ (_ : 0 < (a H₀).re), (rootSpace h (a : h → ℂ)).toSubmodule := by
  simp only [positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]

private theorem nonnegative_toSubmodule (H₀ : h) :
    (nonnegativeRootSubalgebra h H₀).toSubmodule =
      ⨆ a : Module.Dual ℂ h, ⨆ (_ : 0 ≤ (a H₀).re), (rootSpace h (a : h → ℂ)).toSubmodule := by
  simp only [nonnegativeRootSubalgebra, LieSubmodule.iSup_toSubmodule]

variable [FiniteDimensional ℂ L]

/-- The constructed negative and nonnegative root subalgebras span the
original complex Lie algebra by its generalized adjoint weight decomposition.

Blueprint: unitary_shimura.root_triangular_decomposition
-/
theorem negative_sup_nonnegative_rootSubalgebra_eq_top (H₀ : h) :
    (positiveRootSubalgebra h (-H₀)).toSubmodule ⊔
      (nonnegativeRootSubalgebra h H₀).toSubmodule = ⊤ := by
  apply top_unique
  have htop := congrArg LieSubmodule.toSubmodule (LieModule.iSup_genWeightSpace_eq_top' ℂ h L)
  simp only [LieSubmodule.top_toSubmodule] at htop
  rw [← htop, LieSubmodule.iSup_toSubmodule]
  apply iSup_le
  intro a
  by_cases ha : (a H₀).re < 0
  · apply le_sup_of_le_left
    rw [positive_toSubmodule]
    have hp : 0 < ((a.toLinear : Module.Dual ℂ h) (-H₀)).re := by
      rw [map_neg]
      simpa only [Complex.neg_re, LieModule.Weight.toLinear_apply] using neg_pos.mpr ha
    exact le_iSup_of_le a.toLinear (le_iSup_of_le hp le_rfl)
  · apply le_sup_of_le_right
    rw [nonnegative_toSubmodule]
    exact le_iSup_of_le a.toLinear (le_iSup_of_le (le_of_not_gt ha) le_rfl)

/-- For a Cartan and an element separating all nonzero roots from zero
by real evaluation, the constructed nonnegative algebra is the Cartan
plus the constructed positive algebra as vector spaces.

Blueprint: unitary_shimura.root_triangular_decomposition
-/
theorem nonnegative_rootSubalgebra_eq_cartan_sup_positive
    [h.IsCartanSubalgebra] (H₀ : h)
    (hreg : ∀ a : Module.Dual ℂ h, rootSpace h (a : h → ℂ) ≠ ⊥ →
      (a H₀).re = 0 → a = 0) :
    (nonnegativeRootSubalgebra h H₀).toSubmodule =
      h.toSubmodule ⊔ (positiveRootSubalgebra h H₀).toSubmodule := by
  have hz : (rootSpace h ((0 : Module.Dual ℂ h) : h → ℂ)).toSubmodule = h.toSubmodule := by
    rw [show ((0 : Module.Dual ℂ h) : h → ℂ) = 0 from rfl, rootSpace_zero_eq]
    rfl
  apply le_antisymm
  · rw [nonnegative_toSubmodule]
    apply iSup_le
    intro a
    apply iSup_le
    intro ha
    by_cases hp : 0 < (a H₀).re
    · exact le_sup_of_le_right
        (by rw [positive_toSubmodule]; exact le_iSup_of_le a (le_iSup_of_le hp le_rfl))
    · by_cases hb : rootSpace h (a : h → ℂ) = ⊥
      · simp only [hb, LieSubmodule.bot_toSubmodule, bot_le]
      · have he : a = 0 := hreg a hb (le_antisymm (le_of_not_gt hp) ha)
        subst a
        rw [hz]
        exact le_sup_left
  · apply sup_le
    · rw [nonnegative_toSubmodule, ← hz]
      exact le_iSup_of_le 0 (le_iSup_of_le (by simp) le_rfl)
    · rw [positive_toSubmodule, nonnegative_toSubmodule]
      exact iSup_le fun a ↦ iSup_le fun ha ↦
        le_iSup_of_le a (le_iSup_of_le (le_of_lt ha) le_rfl)


/-- Positive real root evaluation and nonpositive real root evaluation
partition the independent generalized root spaces of the original Lie algebra.

Blueprint: unitary_shimura.root_triangular_decomposition
-/
theorem isCompl_positive_nonpositive_rootSubalgebra (H₀ : h) :
    IsCompl (positiveRootSubalgebra h H₀).toSubmodule
      (nonnegativeRootSubalgebra h (-H₀)).toSubmodule := by
  have hind : iSupIndep fun a : Module.Dual ℂ h ↦
      (rootSpace h (a : h → ℂ)).toSubmodule :=
    LieSubmodule.iSupIndep_toSubmodule.mpr
      ((iSupIndep_genWeightSpace ℂ h L).comp DFunLike.coe_injective)
  have hdisj : Disjoint {a : Module.Dual ℂ h | 0 < (a H₀).re}
      {a : Module.Dual ℂ h | 0 ≤ (a (-H₀)).re} := by
    apply Set.disjoint_left.mpr
    intro a ha hb
    have hb' : (a H₀).re ≤ 0 := by
      simpa only [Set.mem_ofPred_eq, map_neg, Complex.neg_re, neg_nonneg] using hb
    exact (not_le_of_gt ha) hb'
  constructor
  · rw [positive_toSubmodule, nonnegative_toSubmodule]
    exact hind.disjoint_biSup_biSup hdisj
  · rw [codisjoint_iff]
    simpa only [neg_neg] using negative_sup_nonnegative_rootSubalgebra_eq_top h (-H₀)

/-- For a regular real root evaluation, the original positive root subalgebra
is complementary to the sum of the original Cartan and negative root subalgebra.

Blueprint: unitary_shimura.root_triangular_decomposition
-/
theorem isCompl_positive_cartan_sup_negative_rootSubalgebra
    [h.IsCartanSubalgebra] (H₀ : h)
    (hreg : ∀ a : Module.Dual ℂ h, rootSpace h (a : h → ℂ) ≠ ⊥ →
      (a H₀).re = 0 → a = 0) :
    IsCompl (positiveRootSubalgebra h H₀).toSubmodule
      (h.toSubmodule ⊔ (positiveRootSubalgebra h (-H₀)).toSubmodule) := by
  have hreg' : ∀ a : Module.Dual ℂ h, rootSpace h (a : h → ℂ) ≠ ⊥ →
      (a (-H₀)).re = 0 → a = 0 := by
    intro a ha he
    apply hreg a ha
    simpa only [map_neg, Complex.neg_re, neg_eq_zero] using he
  rw [← nonnegative_rootSubalgebra_eq_cartan_sup_positive h (-H₀) hreg']
  exact isCompl_positive_nonpositive_rootSubalgebra h H₀

/-- The original Cartan has zero intersection with every positive root sum.

Blueprint: unitary_shimura.root_triangular_decomposition
-/
theorem disjoint_cartan_positive_rootSubalgebra
    [h.IsCartanSubalgebra] (H₀ : h) :
    Disjoint h.toSubmodule (positiveRootSubalgebra h H₀).toSubmodule := by
  have hz : (rootSpace h ((0 : Module.Dual ℂ h) : h → ℂ)).toSubmodule =
      h.toSubmodule := by
    rw [show ((0 : Module.Dual ℂ h) : h → ℂ) = 0 from rfl, rootSpace_zero_eq]
    rfl
  have hle : h.toSubmodule ≤ (nonnegativeRootSubalgebra h (-H₀)).toSubmodule := by
    rw [← hz, nonnegative_toSubmodule]
    exact le_iSup_of_le (0 : Module.Dual ℂ h) (le_iSup_of_le (by simp) le_rfl)
  exact (isCompl_positive_nonpositive_rootSubalgebra h H₀).disjoint.symm.mono_left hle

end Langlands.RealCoveringGroups
