import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.ComplexifiedRootEquiv
import LanglandsLean.RepresentationTheory.RealCoveringGroups.WeylOperators

/-! # Extending the real Cartan reflection to its complexification -/

noncomputable section

open LieAlgebra LieModule Langlands.RootData
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]
  [FiniteDimensional ℝ L] [IsKilling ℝ L]
  (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]

local notation "h" => complexifiedLieSubalgebra a
local instance : (h).IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
local instance : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification

set_option backward.isDefEq.respectTransparency false in
/-- The canonical complex coreflection restricts to the canonical real
coreflection under the existing root and coroot comparisons. -/
theorem complexifiedCartan_coreflection_one_tmul
    (α : a.root) (β : (h).root)
    (hval : ∀ (X : a) (Z : h), (Z : ℂ ⊗[ℝ] L) = 1 ⊗ₜ[ℝ] (X : L) →
      β.1 Z = (α.1 X : ℂ))
    (hcoroot : ((IsKilling.coroot β.1 : h) : ℂ ⊗[ℝ] L) =
      (1 : ℂ) ⊗ₜ[ℝ] ((IsKilling.coroot α.1 : a) : L))
    (X : a) (hX : (1 : ℂ) ⊗ₜ[ℝ] (X : L) ∈ h) :
    (((IsKilling.rootSystem h).coreflection β) ⟨_, hX⟩ : ℂ ⊗[ℝ] L) =
      (1 : ℂ) ⊗ₜ[ℝ] (((IsKilling.rootSystem a).coreflection α) X : L) := by
  change (1 : ℂ) ⊗ₜ[ℝ] (X : L) - β.1 ⟨_, hX⟩ •
      ((IsKilling.coroot β.1 : h) : ℂ ⊗[ℝ] L) =
    (1 : ℂ) ⊗ₜ[ℝ] ((X : L) - α.1 X • ((IsKilling.coroot α.1 : a) : L))
  rw [hval X ⟨_, hX⟩ rfl, hcoroot, TensorProduct.tmul_sub, TensorProduct.tmul_smul]
  congr 1

omit [FiniteDimensional ℝ L] [IsKilling ℝ L] [a.IsCartanSubalgebra]
  [IsTriangularizable ℝ a L] in
set_option backward.isDefEq.respectTransparency false in
/-- A complex linear rank-one comparison on the real Cartan determines
the same comparison on the full complexified Cartan. -/
theorem cartan_operator_factor_of_real_cartan
    {M : Type*} [AddCommGroup M] [Module ℂ M]
    (J : h →ₗ[ℂ] M) (T : Module.End ℂ M) (S : Module.End ℂ h) (z : ℂ)
    (hreal : ∀ (X : a) (hX : (1 : ℂ) ⊗ₜ[ℝ] (X : L) ∈ h),
      T (J ⟨_, hX⟩) = J (normalizedWeylFactor S z ⟨_, hX⟩)) :
    ∀ Z, T (J Z) = J (normalizedWeylFactor S z Z) := by
  have hzero : T.comp J - J.comp (normalizedWeylFactor S z) = 0 := by
    apply complexifiedLieSubalgebra_linearMap_eq_zero_of_one_tmul a
    intro X hX
    exact sub_eq_zero.mpr (hreal X hX)
  exact fun Z ↦ DFunLike.congr_fun (sub_eq_zero.mp hzero) Z

end Langlands.RealCoveringGroups
