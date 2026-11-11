import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteRepresentationIrreducibility
import LanglandsLean.RepresentationTheory.RealCoveringGroups.HighestWeightVector

/-!
# Highest weights of the original differentiated finite representation

Home node: unitary_shimura.finite_representation_highest_weight.
The module is the actual complexified differential of the original smooth
representation. Its irreducibility, highest vector, and weight subtraction
are conclusions of the preceding representation theorems.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped Manifold ContDiff TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

local instance finiteHighestWeightRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {E H K V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [LieGroup I ∞ K] [T2Space K] [ConnectedSpace K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

/-- The actual differentiated action of an irreducible connected-group
representation has a usual highest-weight vector and the weight subtraction
property for the specified positive root spaces and triangular subalgebras.

Blueprint: unitary_shimura.finite_representation_highest_weight
-/
theorem exists_highestWeight_actual_finiteRepresentation
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (h nNegative nPositive b : LieSubalgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I K))
    [LieRing.IsNilpotent h]
    (hspan : nNegative.toSubmodule ⊔ b.toSubmodule = ⊤)
    (hb : b.toSubmodule = h.toSubmodule ⊔ nPositive.toSubmodule)
    {J : Type*} (α : J → Module.Dual ℂ h) (H₀ : h)
    (hpos : ∀ j, 0 < (α j H₀).re)
    (hp : nPositive.toSubmodule ≤
      ⨆ j, (LieModule.weightSpace (ℂ ⊗[ℝ] GroupLieAlgebra I K) ((α j) : h → ℂ)).toSubmodule)
    (hn : nNegative.toSubmodule ≤ ⨆ j,
      (LieModule.weightSpace (ℂ ⊗[ℝ] GroupLieAlgebra I K)
        (fun H : h ↦ -(α j H))).toSubmodule) :
    let d := complexifiedFiniteRepresentationLieHom hV ρ hρ
    letI : LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra I K) V := LieRingModule.compLieHom V d
    letI : LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I K) V := LieModule.compLieHom V d
    ∃ highest : Module.Dual ℂ h, ∃ v : V, IsHighestWeightVector h nPositive highest v ∧
      ∀ ξ : Module.Dual ℂ h, LieModule.weightSpace V (ξ : h → ℂ) ≠ ⊥ →
        highest - ξ ∈ AddSubmonoid.closure (Set.range α) := by
  intro d
  let : LieRingModule (ℂ ⊗[ℝ] GroupLieAlgebra I K) V := LieRingModule.compLieHom V d
  let : LieModule ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I K) V := LieModule.compLieHom V d
  let : Module.Finite ℂ V := hV
  let : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ K) ρ.asModule
  let : LieModule.IsIrreducible ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I K) V :=
    isIrreducible_complexifiedFiniteRepresentation hV ρ hρ
  obtain ⟨highest, v, hv⟩ :=
    exists_highestWeightVector_of_positive_weight_spaces (V := V) h nPositive α H₀ hpos hp
  refine ⟨highest, v, hv, fun ξ hξ ↦ ?_⟩
  exact IsHighestWeightVector.sub_weight_mem_closure h nNegative nPositive b
    hspan hb α hn highest v hv ξ hξ

end Langlands.RealCoveringGroups
