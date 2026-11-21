import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Tactic.NormNum

/-!
# The induced topology of the real Spin group
-/

namespace Langlands.ClassicalAndExceptionalGroups

variable {M : Type*} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]

/-- The original Clifford algebra of a finite real quadratic module is
finite dimensional, by the existing exterior-algebra comparison and basis.

Blueprint: classical_and_exceptional_groups.spin_vector_action
-/
theorem finiteDimensional_cliffordAlgebra (Q : QuadraticForm ℝ M) :
    FiniteDimensional ℝ (CliffordAlgebra Q) := by
  classical
  let : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  exact ((Module.finBasis ℝ M).ExteriorAlgebra.map
    (CliffordAlgebra.equivExterior Q).symm).finiteDimensional_of_finite

/-- In its module topology the real Clifford Spin group is a topological group.

Blueprint: classical_and_exceptional_groups.spin_vector_action
-/
theorem isTopologicalGroup_spinGroup (Q : QuadraticForm ℝ M)
    [TopologicalSpace (CliffordAlgebra Q)] [IsModuleTopology ℝ (CliffordAlgebra Q)] :
    IsTopologicalGroup (spinGroup Q) := by
  have : FiniteDimensional ℝ (CliffordAlgebra Q) := finiteDimensional_cliffordAlgebra Q
  have : IsTopologicalRing (CliffordAlgebra Q) :=
    IsModuleTopology.isTopologicalRing ℝ (CliffordAlgebra Q)
  have hstar : Continuous (star : CliffordAlgebra Q → CliffordAlgebra Q) := by
    change Continuous (fun x : CliffordAlgebra Q ↦
      CliffordAlgebra.reverse (CliffordAlgebra.involute x))
    exact (IsModuleTopology.continuous_of_linearMap
      (CliffordAlgebra.reverse (Q := Q))).comp
        (IsModuleTopology.continuous_of_linearMap
          (CliffordAlgebra.involute (Q := Q)).toLinearMap)
  have : ContinuousInv (spinGroup Q) := ⟨by
    apply continuous_induced_rng.mpr
    change Continuous (fun x : spinGroup Q ↦ star (x : CliffordAlgebra Q))
    exact hstar.comp continuous_subtype_val⟩
  exact {}

end Langlands.ClassicalAndExceptionalGroups
