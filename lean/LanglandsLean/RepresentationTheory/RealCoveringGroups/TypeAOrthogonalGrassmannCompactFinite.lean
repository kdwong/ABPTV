import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOrthogonalGrassmannRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCoinductionExactness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteCompactIntertwinerLifting
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFiniteSubrepresentations

/-! # Smooth compact-finite functions on real Grassmannians -/

noncomputable section

open Matrix Representation
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

open scoped SpecialOrthogonalCayley
attribute [local instance] LieRing.ofAssociativeRing
set_option quotPrecheck false

variable {J : Type*} [Fintype J] [DecidableEq J]

local notation "K" => typeAGeneralLinearOrthogonalSubgroup J
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iₖ" => 𝓘(ℝ, ↥S)
local notation "B[" A "]" => typeAOrthogonalBlockSubgroup A
local notation "T[" A "]" => Representation.trivial ℂ (B[A]) ℂ
local notation "P[" A "]" => coind (B[A]).subtype T[A]

/-- The smooth compact-finite functions on the real Grassmannian,
as a subrepresentation of the original block coinduction.

Blueprint: unitary_shimura.type_a_orthogonal_grassmann_compact_finite
-/
def typeAOrthogonalGrassmannCompactFiniteFunctions (A : Finset J) (b : J) :
    Subrepresentation P[A] :=
  let := typeAOrthogonalChartedSpace b
  smoothLocallyFinitePart Iₖ P[A]

/-- Membership in this subrepresentation is smoothness of the quotient
function together with compact finiteness for its original translation action.

Blueprint: unitary_shimura.type_a_orthogonal_grassmann_compact_finite
-/
theorem mem_typeAOrthogonalGrassmannCompactFiniteFunctions_iff
    (A : Finset J) (b : J) (f : coindV (B[A]).subtype T[A]) :
    let := typeAOrthogonalChartedSpace b
    f ∈ typeAOrthogonalGrassmannCompactFiniteFunctions A b ↔
      ContMDiff Iₖ 𝓘(ℝ, ℂ) ∞ f.val ∧ f ∈ kFiniteVectors P[A] := by
  let := typeAOrthogonalChartedSpace b
  let := lieGroup_typeAOrthogonal b
  change f ∈ smoothLocallyFinitePart Iₖ P[A] ↔ _
  rw [smoothLocallyFinitePart_coind_eq_smoothFiniteCoinduced]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The smooth compact-finite Grassmannian representation is semisimple.

Blueprint: unitary_shimura.type_a_orthogonal_grassmann_compact_finite
-/
theorem isSemisimple_typeAOrthogonalGrassmannCompactFiniteFunctions
    (A : Finset J) (b : J) :
    let Z := typeAOrthogonalGrassmannCompactFiniteFunctions A b
    IsSemisimpleRepresentation (k := ℂ) (G := K) (V := Z.toSubmodule) Z.toRepresentation := by
  let := typeAOrthogonalChartedSpace b
  let := compactSpace_typeAGeneralLinearOrthogonalSubgroup b
  exact isSemisimpleRepresentation_of_smoothLocallyFinite _
    (isSmoothLocallyFinite_smoothLocallyFinitePart (I := Iₖ) P[A])

/-- An irreducible constituent of the smooth compact-finite Grassmannian
functions is finite-dimensional with smooth orbit maps.

Blueprint: unitary_shimura.type_a_orthogonal_grassmann_compact_finite
-/
theorem finite_smooth_of_typeAOrthogonalGrassmannCompactFiniteFunctions
    (A : Finset J) (b : J) {W : Type*}
    [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
    (τ : Representation ℂ K W) [Representation.IsIrreducible τ]
    (f : τ.IntertwiningMap (typeAOrthogonalGrassmannCompactFiniteFunctions A b).toRepresentation)
    (hf : Function.Injective f) :
    let := typeAOrthogonalChartedSpace b
    ∃ hW : Module.Finite ℂ W, IsSmoothFiniteRepresentation (I := Iₖ) hW τ := by
  let := typeAOrthogonalChartedSpace b
  exact IsSmoothLocallyFinite.finite_smooth_of_irreducible
    ((isSmoothLocallyFinite_smoothLocallyFinitePart (I := Iₖ) P[A]).of_injective f hf)

end Langlands.RealCoveringGroups
