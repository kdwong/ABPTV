import LanglandsLean.RepresentationTheory.RealCoveringGroups.HighestWeightLowering
import Mathlib.Algebra.Lie.Weights.Linear
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Finset.Max

/-!
# Highest-weight vectors and their existence

Home nodes: unitary_shimura.highest_weight_vector and
unitary_shimura.highest_weight_vector_existence.
A highest-weight vector is a nonzero Cartan-weight vector killed by
the specified positive subalgebra. Generation and weight subtraction
are consequences of these conditions, not parts of the definition.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Langlands.RealCoveringGroups

variable {L V : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]

/-- A highest-weight vector is a nonzero weight vector annihilated by
the positive root subalgebra, relative to the specified Cartan and
positive subalgebra of the original represented Lie algebra.

Blueprint: unitary_shimura.highest_weight_vector
-/
def IsHighestWeightVector (h nPositive : LieSubalgebra ℂ L)
    (highest : Module.Dual ℂ h) (v : V) : Prop :=
  v ≠ 0 ∧ v ∈ LieModule.weightSpace V (highest : h → ℂ) ∧
    ∀ X ∈ nPositive, ⁅X, v⁆ = 0

/-- A finite-dimensional complex Lie module has a highest-weight vector
when the positive subalgebra is contained in the sum of ordinary weight
spaces whose weights have positive real part on a prescribed Cartan element.

Blueprint: unitary_shimura.highest_weight_vector_existence
-/
theorem exists_highestWeightVector_of_positive_weight_spaces
    [FiniteDimensional ℂ V] [Nontrivial V]
    (h nPositive : LieSubalgebra ℂ L) [LieRing.IsNilpotent h]
    {J : Type*} (α : J → Module.Dual ℂ h) (H₀ : h)
    (hpos : ∀ j, 0 < (α j H₀).re)
    (hp : nPositive.toSubmodule ≤
      ⨆ j, (LieModule.weightSpace L ((α j) : h → ℂ)).toSubmodule) :
    ∃ highest : Module.Dual ℂ h, ∃ v : V,
      IsHighestWeightVector h nPositive highest v := by
  classical
  let : Nonempty (LieModule.Weight ℂ h V) := by
    by_contra! hn
    simpa only [iSup_of_empty, bot_ne_top] using LieModule.iSup_genWeightSpace_eq_top' ℂ h V
  obtain ⟨χ, _, hmax⟩ := Finset.exists_max_image
    (Finset.univ : Finset (LieModule.Weight ℂ h V)) (fun ψ ↦ (ψ H₀).re) Finset.univ_nonempty
  obtain ⟨v, hv, hact⟩ := LieModule.exists_forall_lie_eq_smul ℂ h V χ
  let P : Submodule ℂ L :=
    { carrier := {X | ⁅X, v⁆ = 0}
      zero_mem' := zero_lie v
      add_mem' := by
        intro X Y hX hY
        change ⁅X, v⁆ = 0 at hX
        change ⁅Y, v⁆ = 0 at hY
        change ⁅X + Y, v⁆ = 0
        rw [add_lie, hX, hY, add_zero]
      smul_mem' := by
        intro c X hX
        change ⁅X, v⁆ = 0 at hX
        change ⁅c • X, v⁆ = 0
        rw [smul_lie, hX, smul_zero] }
  have hkill (j : J) (X : L)
      (hX : X ∈ LieModule.weightSpace L ((α j) : h → ℂ)) : X ∈ P := by
    change ⁅X, v⁆ = 0
    by_contra hn
    have hw : ⁅X, v⁆ ∈ LieModule.weightSpace V
        ((χ.toLinear + α j : Module.Dual ℂ h) : h → ℂ) := by
      apply (LieModule.mem_weightSpace _ _).mpr
      intro H
      have hXH := (LieModule.mem_weightSpace _ _).mp hX H
      change ⁅(H : L), X⁆ = α j H • X at hXH
      have hvH := hact H
      change ⁅(H : L), v⁆ = χ H • v at hvH
      change ⁅(H : L), ⁅X, v⁆⁆ = (χ H + α j H) • ⁅X, v⁆
      rw [leibniz_lie, hXH, hvH, smul_lie, lie_smul]
      module
    have ho : LieModule.weightSpace V
        ((χ.toLinear + α j : Module.Dual ℂ h) : h → ℂ) ≠ ⊥ := by
      intro he
      exact hn (by simpa only [he, LieSubmodule.mem_bot] using hw)
    let ψ : LieModule.Weight ℂ h V :=
      ⟨χ.toLinear + α j, ne_bot_of_le_ne_bot ho
        (LieModule.weightSpace_le_genWeightSpace V
          ((χ.toLinear + α j : Module.Dual ℂ h) : h → ℂ))⟩
    have hle := hmax ψ (Finset.mem_univ ψ)
    change (χ H₀ + α j H₀).re ≤ (χ H₀).re at hle
    rw [Complex.add_re] at hle
    have hpositive := hpos j
    linarith
  have hpP : nPositive.toSubmodule ≤ P := hp.trans (iSup_le fun j X hX ↦ hkill j X hX)
  refine ⟨χ.toLinear, v, hv, ?_, fun X hX ↦ hpP hX⟩
  exact (LieModule.mem_weightSpace _ _).mpr hact

/-- The usual highest-weight-vector conditions imply the positive-weight
subtraction property in an irreducible module with the indicated triangular sum.

Blueprint: unitary_shimura.highest_weight_vector_existence
-/
theorem IsHighestWeightVector.sub_weight_mem_closure
    [LieModule.IsIrreducible ℂ L V]
    (h nNegative nPositive b : LieSubalgebra ℂ L) [LieRing.IsNilpotent h]
    (hspan : nNegative.toSubmodule ⊔ b.toSubmodule = ⊤)
    (hb : b.toSubmodule = h.toSubmodule ⊔ nPositive.toSubmodule)
    {J : Type*} (α : J → Module.Dual ℂ h)
    (hn : nNegative.toSubmodule ≤
      ⨆ j, (LieModule.weightSpace L (fun H : h ↦ -(α j H))).toSubmodule)
    (highest : Module.Dual ℂ h) (v : V)
    (hv : IsHighestWeightVector h nPositive highest v)
    (ξ : Module.Dual ℂ h) (hξ : LieModule.weightSpace V (ξ : h → ℂ) ≠ ⊥) :
    highest - ξ ∈ AddSubmonoid.closure (Set.range α) :=
  highestWeight_sub_weight_mem_closure_of_annihilated_positive h nNegative nPositive b
    hspan hb α hn highest v hv.1 hv.2.1 hv.2.2 ξ hξ

end Langlands.RealCoveringGroups
