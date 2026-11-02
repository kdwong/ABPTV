module

public import TauCeti.Algebra.Lie.UniversalEnveloping.Casimir

public section

noncomputable section
open LieAlgebra LieModule
namespace TauCeti

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [IsKilling K L]

theorem representation_casimirElement_adjoint (z : L) :
    UniversalEnvelopingAlgebra.representation K L L (casimirElement K L) z = z := by
  classical
  let b := Module.finBasis K L
  have hC : UniversalEnvelopingAlgebra.representation K L L (casimirElement K L) z =
      ∑ i, ⁅b i, ⁅killingDualBasis b i, z⁆⁆ := by
    rw [casimirElement_eq_sum b, map_sum, LinearMap.sum_apply]
    simp only [map_mul, Module.End.mul_apply, UniversalEnvelopingAlgebra.representation_ι]
    rfl
  apply (LinearMap.ker_eq_bot.mp (IsKilling.ker_killingForm_eq_bot K L))
  ext w
  rw [hC, map_sum, LinearMap.sum_apply]
  change (∑ i, killingForm K L ⁅b i, ⁅killingDualBasis b i, z⁆⁆ w) =
    LinearMap.trace K L ((ad K L z).comp (ad K L w))
  rw [← sum_killingForm_killingDualBasis_eq_trace b]
  apply Finset.sum_congr rfl
  intro i hi
  change killingForm K L ⁅b i, ⁅killingDualBasis b i, z⁆⁆ w =
    killingForm K L ⁅z, ⁅w, b i⁆⁆ (killingDualBasis b i)
  calc
    killingForm K L ⁅b i, ⁅killingDualBasis b i, z⁆⁆ w =
        killingForm K L w ⁅b i, ⁅killingDualBasis b i, z⁆⁆ :=
      traceForm_comm K L L _ _
    _ = killingForm K L ⁅w, b i⁆ ⁅killingDualBasis b i, z⁆ :=
      (traceForm_apply_lie_apply K L L _ _ _).symm
    _ = killingForm K L ⁅⁅w, b i⁆, killingDualBasis b i⁆ z :=
      (traceForm_apply_lie_apply K L L _ _ _).symm
    _ = killingForm K L z ⁅⁅w, b i⁆, killingDualBasis b i⁆ :=
      traceForm_comm K L L _ _
    _ = killingForm K L ⁅z, ⁅w, b i⁆⁆ (killingDualBasis b i) :=
      (traceForm_apply_lie_apply K L L _ _ _).symm

end TauCeti

