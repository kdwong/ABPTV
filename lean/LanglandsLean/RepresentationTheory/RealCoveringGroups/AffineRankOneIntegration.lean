import LanglandsLean.AlgebraicGeometry.RealPointsLinearRepresentation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LinearRankOneIntegration
import TauCeti.Geometry.Lie.AutomaticSmoothness
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Group.Units

/-!
# Rank-one integration for the original real algebraic group

The home node is `unitary_shimura.affine_rank_one_integration`, in
`RepresentationTheory.RealCoveringGroups`. The source in ABPTV is the
integration paragraph following (4.3), p. 710.

## Conversion glossary

The source of the integrating map is Ma's original real SL2, with its
existing smooth atlas and actual tangent Lie bracket. The target is
the original `points ℝ G ℝ` of the original algebraic-group scheme,
with `realPointsTopology G` and a given compatible finite-dimensional
boundaryless Lie structure. No point carrier, topology, or Lie bracket
is replaced. Affineness gives the Hausdorff property.

The actual algebraic embedding constructs the faithful continuous real
matrix representation. `Algebra.ofId.mapMatrix` extends its entries
along the existing inclusion of real into complex numbers.
`Matrix.toLinAlgEquiv'` and `Module.End.toContinuousLinearMap` give
the standard action on the finite-dimensional complex space
`Fin n → ℂ`. `Units.map` sends the original invertible matrices to
the actual units of that endomorphism algebra. These are comparison
maps used in the proof, not new definitions of the algebraic group.
The checked TauCeti automatic smoothness theorem makes this actual
continuous representation smooth. The checked linear integration
theorem then constructs the map and its full differential, deriving
the required two-pi period rather than assuming it.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Scheme
namespace Langlands.RealCoveringGroups

private def complexMatrixContinuousAlgEquiv (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℝ] ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) :=
  ((Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] Module.End ℂ (Fin n → ℂ)).trans
    (Module.End.toContinuousLinearMap (Fin n → ℂ))).restrictScalars ℝ

/-- The usual real algebra homomorphism sending a real matrix to its complex continuous linear action.

Blueprint: unitary_shimura.affine_rank_one_integration
-/
def realMatrixComplexContinuousAlgHom (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →ₐ[ℝ] ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) :=
  (complexMatrixContinuousAlgEquiv n).toAlgHom.comp (Algebra.ofId ℝ ℂ).mapMatrix

/-- Extension of real matrix entries to the complex continuous linear action is injective.

Blueprint: unitary_shimura.affine_rank_one_integration
-/
theorem injective_realMatrixComplexContinuousAlgHom (n : ℕ) :
    Function.Injective (realMatrixComplexContinuousAlgHom n) := by
  intro A B h
  have hm := (complexMatrixContinuousAlgEquiv n).injective h
  apply Matrix.ext
  intro i j
  apply Complex.ofReal_injective
  exact congrFun (congrFun hm i) j

/-- The complex continuous linear action depends continuously on the real matrix entries.

Blueprint: unitary_shimura.affine_rank_one_integration
-/
theorem continuous_realMatrixComplexContinuousAlgHom (n : ℕ) :
    Continuous (realMatrixComplexContinuousAlgHom n) :=
  (realMatrixComplexContinuousAlgHom n).toLinearMap.continuous_of_finiteDimensional

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The complex representation obtained from an actual real matrix representation by its usual complex linear action.

Blueprint: unitary_shimura.affine_rank_one_integration
-/
def complexRepresentationOfRealMatrices {n : ℕ}
    (R : G →* Matrix.GeneralLinearGroup (Fin n) ℝ) :
    G →* ((Fin n → ℂ) →L[ℂ] (Fin n → ℂ))ˣ :=
  (Units.map (realMatrixComplexContinuousAlgHom n).toMonoidHom).comp R

omit [TopologicalSpace G] in
/-- The usual complex linear action preserves faithfulness of a real matrix representation.

Blueprint: unitary_shimura.affine_rank_one_integration
-/
theorem injective_complexRepresentationOfRealMatrices {n : ℕ}
    (R : G →* Matrix.GeneralLinearGroup (Fin n) ℝ) (hRi : Function.Injective R) :
    Function.Injective (complexRepresentationOfRealMatrices R) :=
  (Units.map_injective (injective_realMatrixComplexContinuousAlgHom n)).comp hRi

/-- The usual complex linear action preserves continuity of a real matrix representation.

Blueprint: unitary_shimura.affine_rank_one_integration
-/
theorem continuous_complexRepresentationOfRealMatrices {n : ℕ}
    (R : G →* Matrix.GeneralLinearGroup (Fin n) ℝ) (hR : Continuous R) :
    Continuous (complexRepresentationOfRealMatrices R) := by
  apply Units.continuous_iff.mpr
  constructor
  · exact (continuous_realMatrixComplexContinuousAlgHom n).comp (Units.continuous_val.comp hR)
  · exact (continuous_realMatrixComplexContinuousAlgHom n).comp
      (Units.continuous_coe_inv.comp hR)

section AlgebraicGroup

open scoped CategoryTheory.MonObj Manifold ContDiff
open Langlands.AlgebraicGeometry

variable (𝔾 : Scheme) [𝔾.Over (Spec (.of ℝ))]
  [IsAlgebraicGroup 𝔾 (Spec (.of ℝ))]

local instance affineRankOneRealPointsTopology : TopologicalSpace (points ℝ 𝔾 ℝ) :=
  realPointsTopology 𝔾

local instance affineRankOneRealPointsT2Space : T2Space (points ℝ 𝔾 ℝ) := by
  have : IsAffine 𝔾 := isAffine_of_isAffineHom (𝔾 ↘ Spec (.of ℝ))
  exact realPoints_t2Space 𝔾

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [ChartedSpace H (points ℝ 𝔾 ℝ)] [LieGroup I ∞ (points ℝ 𝔾 ℝ)]

local instance affineRankOneLieGroupMinSmoothness :
    LieGroup I (minSmoothness ℝ 3) (points ℝ 𝔾 ℝ) :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

/-- Every prescribed real matrix sl2 Lie homomorphism into the actual Lie algebra of the original real algebraic group has a unique smooth integration on the original real SL2. The faithful representation and its smoothness are constructed, rather than supplied.

Blueprint: unitary_shimura.affine_rank_one_integration
-/
theorem existsUnique_rankOneHom_of_algebraicGroup
    (φ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆
      GroupLieAlgebra I (points ℝ 𝔾 ℝ)) :
    ∃! Φ : RealCoveringGroup.RealSL 2 →* points ℝ 𝔾 ℝ,
      ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ Φ ∧
      ∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I Φ 1 X = φ (sl2TangentLieEquiv X) := by
  obtain ⟨n, R, hRi, hR⟩ := exists_faithful_continuous_matrixRepresentation 𝔾
  let R' := complexRepresentationOfRealMatrices R
  have hRi' : Function.Injective R' := injective_complexRepresentationOfRealMatrices R hRi
  have hR' : Continuous R' := continuous_complexRepresentationOfRealMatrices R hR
  have hs : ContMDiff I 𝓘(ℝ, (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) ∞ R' :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom R' hR'
  exact existsUnique_rankOneHom_of_faithful R' hs hRi' φ

end AlgebraicGroup

end Langlands.RealCoveringGroups
