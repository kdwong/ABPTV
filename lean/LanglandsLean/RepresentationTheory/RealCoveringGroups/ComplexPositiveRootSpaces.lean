import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexifiedCartanCharacters
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootTriangularDecomposition

/-!
# The original positive root sum under complexification

The positive subalgebra of the actual complexified Cartan at the given
original real element is the scalar-extension image of the original
real positive root sum. The existing real and imaginary part maps
compare the actual root equations, and the existing character extension
supplies the complex linear extension of each real root functional.

Real root regularity implies the required complex root regularity.
Vanishing of Lie evaluation on the real positive sum extends to the
whole complex positive subalgebra. Combined with the original real
Cartan evaluation, these facts construct the central parameter character
and its identity under the stated linear evaluation.

The complexified Cartan, positiveRootSubalgebra and Submodule.baseChange
retain their existing definitions as actual image subspaces. Tensor
notation denotes the ordinary scalar extension, with 1 tensor X the
canonical image of the original real vector X.

Home node: `unitary_shimura.infinitesimal_character`.
-/

noncomputable section

open LieAlgebra LieModule
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [IsKilling ℝ L]
  (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]

local instance positiveComplexCartan : (complexifiedLieSubalgebra a).IsCartanSubalgebra :=
  isCartanSubalgebra_complexifiedLieSubalgebra a

local instance positiveComplexKilling : IsKilling ℂ (ℂ ⊗[ℝ] L) :=
  isKilling_complexification

set_option backward.isDefEq.respectTransparency false in
/-- A real root vector belongs to the complex root space of the existing
character extension with its prescribed original real-generator values. -/
theorem one_tmul_mem_rootSpace_of_character_extension
    (α : a → ℝ) (χ : Module.Dual ℂ (complexifiedLieSubalgebra a))
    (hχ : ∀ X : a, ∀ hX : (1 : ℂ) ⊗ₜ[ℝ] (X : L) ∈ complexifiedLieSubalgebra a,
      χ ⟨_, hX⟩ = (α X : ℂ))
    {x : L} (hx : x ∈ rootSpace a α) :
    (1 : ℂ) ⊗ₜ[ℝ] x ∈ rootSpace (complexifiedLieSubalgebra a) χ := by
  let h := complexifiedLieSubalgebra a
  let F : h →ₗ[ℂ] (ℂ ⊗[ℝ] L) :=
    (((LieAlgebra.ad ℂ (ℂ ⊗[ℝ] L)).toLinearMap.flip ((1 : ℂ) ⊗ₜ[ℝ] x)).comp
      h.incl.toLinearMap) - χ.smulRight ((1 : ℂ) ⊗ₜ[ℝ] x)
  have hF : F = 0 := by
    apply complexifiedLieSubalgebra_linearMap_eq_zero_of_one_tmul a
    intro X hX
    change ⁅(1 : ℂ) ⊗ₜ[ℝ] (X : L), (1 : ℂ) ⊗ₜ[ℝ] x⁆ -
      χ ⟨_, hX⟩ • ((1 : ℂ) ⊗ₜ[ℝ] x) = 0
    have hbracket : ⁅(X : L), x⁆ = α X • x :=
      IsKilling.lie_eq_smul_of_mem_rootSpace hx X
    rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul, hbracket, hχ X hX]
    simp only [TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_eq_mul,
      Algebra.smul_def, mul_one, Complex.coe_algebraMap, sub_self]
  apply weightSpace_le_genWeightSpace
  apply (mem_weightSpace _ _).mpr
  intro Z
  have he := LinearMap.congr_fun hF Z
  change ⁅(Z : ℂ ⊗[ℝ] L), (1 : ℂ) ⊗ₜ[ℝ] x⁆ - χ Z • ((1 : ℂ) ⊗ₜ[ℝ] x) = 0 at he
  exact sub_eq_zero.mp he

set_option backward.isDefEq.respectTransparency false in
omit [IsTriangularizable ℝ a L] in
/-- Every real-linear scalar part of a complex root vector belongs to the
real root space specified by the original real-generator values. -/
theorem complexificationPart_mem_rootSpace_of_character_restriction
    (α : a → ℝ) (χ : Module.Dual ℂ (complexifiedLieSubalgebra a))
    (hχ : ∀ X : a, ∀ hX : (1 : ℂ) ⊗ₜ[ℝ] (X : L) ∈ complexifiedLieSubalgebra a,
      χ ⟨_, hX⟩ = (α X : ℂ))
    (p : ℂ →ₗ[ℝ] ℝ) {z : ℂ ⊗[ℝ] L}
    (hz : z ∈ rootSpace (complexifiedLieSubalgebra a) χ) :
    complexificationPart p z ∈ rootSpace a α := by
  apply weightSpace_le_genWeightSpace
  apply (mem_weightSpace _ _).mpr
  intro X
  have hX : (1 : ℂ) ⊗ₜ[ℝ] (X : L) ∈ complexifiedLieSubalgebra a :=
    ⟨(1 : ℂ) ⊗ₜ[ℝ] X, rfl⟩
  have he := IsKilling.lie_eq_smul_of_mem_rootSpace hz (⟨_, hX⟩ : complexifiedLieSubalgebra a)
  rw [hχ X hX] at he
  have hr := congrArg (complexificationPart p) he
  change complexificationPart p ⁅(1 : ℂ) ⊗ₜ[ℝ] (X : L), z⁆ =
    complexificationPart p ((α X : ℂ) • z) at hr
  have hl : complexificationPart p ⁅(1 : ℂ) ⊗ₜ[ℝ] (X : L), z⁆ =
      ⁅(X : L), complexificationPart p z⁆ := by
    rw [← lie_skew ((1 : ℂ) ⊗ₜ[ℝ] (X : L)) z, map_neg,
      complexificationPart_lie_one_tmul, lie_skew]
  rw [hl] at hr
  have hs : complexificationPart p ((α X : ℂ) • z) =
      α X • complexificationPart p z := by
    change complexificationPart p ((α X : ℝ) • z) = _
    exact map_smul (complexificationPart p) (α X) z
  exact hr.trans hs

set_option backward.isDefEq.respectTransparency false in
/-- At the original real Cartan element, the existing complex positive
subalgebra is the actual scalar-extension image of the real positive sum. -/
theorem positiveRootSubalgebra_complexified_eq_baseChange
    (H : a) (HC : complexifiedLieSubalgebra a)
    (hHC : (HC : ℂ ⊗[ℝ] L) = (1 : ℂ) ⊗ₜ[ℝ] (H : L)) :
    (positiveRootSubalgebra (complexifiedLieSubalgebra a) HC).toSubmodule =
      (⨆ α : {α : a.root // 0 < α.1 H},
        (rootSpace a (α.1.1 : a → ℝ)).toSubmodule).baseChange ℂ := by
  classical
  let h := complexifiedLieSubalgebra a
  let N := ⨆ α : {α : a.root // 0 < α.1 H},
    (rootSpace a (α.1.1 : a → ℝ)).toSubmodule
  change (positiveRootSubalgebra h HC).toSubmodule = N.baseChange ℂ
  apply le_antisymm
  · change (⨆ χ : Module.Dual ℂ h, ⨆ (_ : 0 < (χ HC).re),
      rootSpace h (χ : h → ℂ)).toSubmodule ≤ N.baseChange ℂ
    simp only [LieSubmodule.iSup_toSubmodule]
    refine iSup_le fun χ ↦ iSup_le fun hpos ↦ ?_
    intro z hz
    by_cases hz₀ : z = 0
    · exact hz₀ ▸ (N.baseChange ℂ).zero_mem
    let w : Weight ℂ h (ℂ ⊗[ℝ] L) := ⟨χ, by
      intro hzero
      apply hz₀
      have hz' : z ∈ genWeightSpace (ℂ ⊗[ℝ] L) (χ : h → ℂ) := hz
      rw [hzero] at hz'
      change z = 0 at hz'
      exact hz'⟩
    have hw : w.IsNonZero := by
      intro hzero
      have he : χ HC = 0 := congrFun hzero HC
      rw [he, Complex.zero_re] at hpos
      exact (lt_irrefl (0 : ℝ)) hpos
    let β : h.root := ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
    obtain ⟨α, hα⟩ := exists_real_root_on_complexified_cartan a β
    have hχ : ∀ X : a, ∀ hX : (1 : ℂ) ⊗ₜ[ℝ] (X : L) ∈ h,
        χ ⟨_, hX⟩ = (α.1 X : ℂ) := hα
    have hH : (1 : ℂ) ⊗ₜ[ℝ] (H : L) ∈ h := ⟨(1 : ℂ) ⊗ₜ[ℝ] H, rfl⟩
    have hvalue : χ HC = (α.1 H : ℂ) := by
      rw [show HC = ⟨_, hH⟩ from Subtype.ext hHC]
      exact hχ H hH
    have hposα : 0 < α.1 H := by simpa only [hvalue, Complex.ofReal_re] using hpos
    have hr := complexificationPart_mem_rootSpace_of_character_restriction
      a (α.1 : a → ℝ) χ hχ Complex.reLm hz
    have hi := complexificationPart_mem_rootSpace_of_character_restriction
      a (α.1 : a → ℝ) χ hχ Complex.imLm hz
    have hrN : complexificationPart Complex.reLm z ∈ N :=
      (le_iSup (fun γ : {α : a.root // 0 < α.1 H} ↦
        (rootSpace a (γ.1.1 : a → ℝ)).toSubmodule) ⟨α, hposα⟩) hr
    have hiN : complexificationPart Complex.imLm z ∈ N :=
      (le_iSup (fun γ : {α : a.root // 0 < α.1 H} ↦
        (rootSpace a (γ.1.1 : a → ℝ)).toSubmodule) ⟨α, hposα⟩) hi
    rw [complexification_eq_parts z]
    exact (N.baseChange ℂ).add_mem (Submodule.tmul_mem_baseChange_of_mem 1 hrN)
      (Submodule.tmul_mem_baseChange_of_mem Complex.I hiN)
  · have hN : N ≤ ((positiveRootSubalgebra h HC).toSubmodule.restrictScalars ℝ).comap
        (TensorProduct.mk ℝ ℂ L 1) := by
      refine iSup_le fun α ↦ ?_
      intro x hx
      let η : a →ₗ[ℝ] ℂ := (Algebra.linearMap ℝ ℂ).comp
        (Weight.toLinear ℝ a L α.1.1)
      obtain ⟨«λ», hvalue, _⟩ := existsUnique_complexified_cartan_character a η
      have hchar : ∀ X : a, ∀ hX : (1 : ℂ) ⊗ₜ[ℝ] (X : L) ∈ h,
          «λ» ⟨_, hX⟩ = (α.1.1 X : ℂ) := by
        intro X hX
        exact hvalue X ⟨_, hX⟩ rfl
      have hxC := one_tmul_mem_rootSpace_of_character_extension
        a (α.1.1 : a → ℝ) «λ».toLinearMap hchar hx
      have hpos : 0 < («λ» HC).re := by
        rw [hvalue H HC hHC]
        exact α.2
      change (1 : ℂ) ⊗ₜ[ℝ] x ∈ ⨆ χ : Module.Dual ℂ h,
        ⨆ (_ : 0 < (χ HC).re), rootSpace h (χ : h → ℂ)
      exact LieSubmodule.mem_iSup_of_mem «λ».toLinearMap
        (LieSubmodule.mem_iSup_of_mem hpos hxC)
    rw [Submodule.baseChange_eq_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    exact hN hx

set_option backward.isDefEq.respectTransparency false in
/-- The original real root-regularity condition implies complex
root regularity at the same original real tensor element. -/
theorem complexified_cartan_root_regular_of_real
    (H : a) (HC : complexifiedLieSubalgebra a)
    (hHC : (HC : ℂ ⊗[ℝ] L) = (1 : ℂ) ⊗ₜ[ℝ] (H : L))
    (hreg : ∀ α : a.root, α.1 H ≠ 0) :
    ∀ β : (complexifiedLieSubalgebra a).root, (β.1 HC).re ≠ 0 := by
  intro β
  obtain ⟨α, hα⟩ := exists_real_root_on_complexified_cartan a β
  have hH : (1 : ℂ) ⊗ₜ[ℝ] (H : L) ∈ complexifiedLieSubalgebra a :=
    ⟨(1 : ℂ) ⊗ₜ[ℝ] H, rfl⟩
  have hvalue : β.1 HC = (α.1 H : ℂ) := by
    rw [show HC = ⟨_, hH⟩ from Subtype.ext hHC]
    exact hα H hH
  rw [hvalue, Complex.ofReal_re]
  exact hreg α

set_option backward.isDefEq.respectTransparency false in
/-- Vanishing on the original real positive root sum implies vanishing
on the whole actual complex positive subalgebra under linear Lie evaluation. -/
theorem positive_complexified_evaluation_zero_of_real
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (H : a) (HC : complexifiedLieSubalgebra a)
    (hHC : (HC : ℂ ⊗[ℝ] L) = (1 : ℂ) ⊗ₜ[ℝ] (H : L))
    (d : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ V) (F : V →ₗ[ℂ] W)
    (hzero : ∀ X : L,
      X ∈ (⨆ α : {α : a.root // 0 < α.1 H},
        (rootSpace a (α.1.1 : a → ℝ)).toSubmodule) →
      ∀ v : V, F (d ((1 : ℂ) ⊗ₜ[ℝ] X) v) = 0)
    (Z : positiveRootSubalgebra (complexifiedLieSubalgebra a) HC) (v : V) :
    F (d (Z : ℂ ⊗[ℝ] L) v) = 0 := by
  let N := ⨆ α : {α : a.root // 0 < α.1 H},
    (rootSpace a (α.1.1 : a → ℝ)).toSubmodule
  let Φ : (ℂ ⊗[ℝ] L) →ₗ[ℂ] W := F.comp (d.toLinearMap.flip v)
  have hN : N.baseChange ℂ ≤ LinearMap.ker Φ := by
    rw [Submodule.baseChange_eq_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨X, hX, rfl⟩
    exact hzero X hX v
  have hZ : (Z : ℂ ⊗[ℝ] L) ∈ N.baseChange ℂ := by
    rw [← positiveRootSubalgebra_complexified_eq_baseChange a H HC hHC]
    exact Z.property
  exact hN hZ

set_option backward.isDefEq.respectTransparency false in
/-- The original real Cartan weight and real positive-root vanishing
construct the central parameter character with its evaluation identity.
Complex root regularity and complex positive-root vanishing are derived. -/
theorem exists_parameter_character_of_real_positive_evaluation
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (H : a) (HC : complexifiedLieSubalgebra a)
    (hHC : (HC : ℂ ⊗[ℝ] L) = (1 : ℂ) ⊗ₜ[ℝ] (H : L))
    (hreg : ∀ α : a.root, α.1 H ≠ 0)
    (η : a →ₗ[ℝ] ℂ) (d : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (F : V →ₗ[ℂ] W)
    (hreal : ∀ (X : a) (v : V), F (d ((1 : ℂ) ⊗ₜ[ℝ] (X : L)) v) = η X • F v)
    (hpositive : ∀ X : L,
      X ∈ (⨆ α : {α : a.root // 0 < α.1 H},
        (rootSpace a (α.1.1 : a → ℝ)).toSubmodule) →
      ∀ v : V, F (d ((1 : ℂ) ⊗ₜ[ℝ] X) v) = 0) :
    let h := complexifiedLieSubalgebra a
    let U := UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] L)
    let i := UniversalEnvelopingAlgebra.lift ℂ ((UniversalEnvelopingAlgebra.ι ℂ).comp h.incl)
    let P := Submodule.span ℂ {u : U |
      ∃ (X : positiveRootSubalgebra h HC) (v : U),
        u = UniversalEnvelopingAlgebra.ι ℂ (X : ℂ ⊗[ℝ] L) * v}
    ∃ («λ» : h →ₗ⁅ℂ⁆ ℂ) (p : Subalgebra.center ℂ U →ₐ[ℂ] UniversalEnvelopingAlgebra ℂ h),
      (∀ (X : a) (Z : h), (Z : ℂ ⊗[ℝ] L) = (1 : ℂ) ⊗ₜ[ℝ] (X : L) →
        «λ» Z = η X) ∧
      (∀ z : Subalgebra.center ℂ U, (z : U) - i (p z) ∈ P) ∧
      ∃ χ : Subalgebra.center ℂ U →ₐ[ℂ] ℂ,
        χ = (UniversalEnvelopingAlgebra.lift ℂ «λ»).comp p ∧
        ∀ (z : Subalgebra.center ℂ U) (v : V),
          F (UniversalEnvelopingAlgebra.lift ℂ d (z : U) v) = χ z • F v := by
  exact exists_real_parameter_character_with_evaluation a HC
    (complexified_cartan_root_regular_of_real a H HC hHC hreg) η d F hreal
    (positive_complexified_evaluation_zero_of_real a H HC hHC d F hpositive)

end Langlands.RealCoveringGroups
