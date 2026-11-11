import LanglandsLean.RepresentationTheory.RealCoveringGroups.HighestWeightVector
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootTriangularDecomposition

/-!
# Highest vectors for the constructed positive generalized root algebra

Home node: unitary_shimura.positive_root_highest_weight.
The highest vector is an ordinary Cartan-weight vector. Generalized
adjoint root vectors annihilate it by maximality of a generalized weight.
No ordinary adjoint weight-space spanning hypothesis is used.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

variable {L V : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]

/-- A maximal generalized weight supplies an ordinary highest-weight vector
annihilated by the constructed positive generalized root subalgebra.

Blueprint: unitary_shimura.positive_root_highest_weight
-/
theorem exists_highestWeightVector_positiveRootSubalgebra
    [FiniteDimensional ℂ V] [Nontrivial V]
    (h : LieSubalgebra ℂ L) [LieRing.IsNilpotent h] (H₀ : h) :
    ∃ highest : Module.Dual ℂ h, ∃ v : V,
      IsHighestWeightVector h (positiveRootSubalgebra h H₀) highest v := by
  classical
  let : Nonempty (LieModule.Weight ℂ h V) := by
    by_contra! hn
    simpa only [iSup_of_empty, bot_ne_top] using LieModule.iSup_genWeightSpace_eq_top' ℂ h V
  obtain ⟨χ, _, hmax⟩ := Finset.exists_max_image
    (Finset.univ : Finset (LieModule.Weight ℂ h V)) (fun ψ ↦ (ψ H₀).re) Finset.univ_nonempty
  obtain ⟨v, hv, hact⟩ := LieModule.exists_forall_lie_eq_smul ℂ h V χ
  have hvWeight : v ∈ LieModule.weightSpace V (χ : h → ℂ) :=
    (LieModule.mem_weightSpace _ _).mpr hact
  have hvGen : v ∈ LieModule.genWeightSpace V (χ : h → ℂ) :=
    LieModule.weightSpace_le_genWeightSpace V (χ : h → ℂ) hvWeight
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
  have hkill (a : Module.Dual ℂ h) (ha : 0 < (a H₀).re)
      (X : L) (hX : X ∈ rootSpace h (a : h → ℂ)) : X ∈ P := by
    change ⁅X, v⁆ = 0
    by_contra hn
    have hm := LieAlgebra.lie_mem_genWeightSpace_of_mem_genWeightSpace hX hvGen
    change ⁅X, v⁆ ∈ LieModule.genWeightSpace V
      ((a + χ.toLinear : Module.Dual ℂ h) : h → ℂ) at hm
    have hg : LieModule.genWeightSpace V
        ((a + χ.toLinear : Module.Dual ℂ h) : h → ℂ) ≠ ⊥ := by
      intro he
      exact hn (by simpa only [he, LieSubmodule.mem_bot] using hm)
    let ψ : LieModule.Weight ℂ h V := ⟨a + χ.toLinear, hg⟩
    have hle := hmax ψ (Finset.mem_univ ψ)
    change (a H₀ + χ H₀).re ≤ (χ H₀).re at hle
    rw [Complex.add_re] at hle
    linarith
  have hpP : (positiveRootSubalgebra h H₀).toSubmodule ≤ P := by
    change (⨆ a : Module.Dual ℂ h, ⨆ (_ : 0 < (a H₀).re),
      rootSpace h (a : h → ℂ)).toSubmodule ≤ P
    rw [LieSubmodule.iSup_toSubmodule]
    apply iSup_le
    intro a
    rw [LieSubmodule.iSup_toSubmodule]
    exact iSup_le fun ha X hX ↦ hkill a ha X hX
  refine ⟨χ.toLinear, v, hv, hvWeight, ?_⟩
  exact fun X hX ↦ hpP hX

end Langlands.RealCoveringGroups
