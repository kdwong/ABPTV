import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBRightCompactConverseCoordinates
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBRightCompactRootRotationData
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBRightSpinCliffordExtension
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteWeyl
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteTensorRankTwo
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteQuarterOperators
import Mathlib.Tactic.Module

/-!
# The converse infinitesimal action on the right compact cover

For $i,j\in J$, put $A_{ij}=E_{ij}-E_{ji}$. An antisymmetric family
$T_{ij}$ satisfying the same four-term bracket identity has a unique
extension to the real orthogonal Lie algebra, given by
$D(X)=\frac12\sum_{i,j}X_{ij}T_{ij}$.

For the converse representation, the intended family is
$T_{ij}=a_{ij}(s_{ij}-1/2)$, where $a_{ij}$ is the actual represented
half-turn on the inducing factor and $s_{ij}$ is the coordinate
transposition on the two-row factor. The diagonal terms are zero.

This is the complete formal draft of the fixed converse Lie-action
obligation. It includes the coordinate extension, Clifford identities,
all tensor brackets, the actual compact Lie action, the finite-normalizer
quarter action and its infinitesimal polynomial, and equivariance for every
element of the full actual normalizer. Verification has not started.
-/

noncomputable section

open CliffordAlgebra LieAlgebra Matrix Module Representation
open Langlands.ClassicalAndExceptionalGroups
open scoped BigOperators TensorProduct

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false
set_option Elab.async false
set_option autoImplicit false
attribute [local instance] LieRing.ofAssociativeRing

attribute [local instance] rightConverseComplexEndAlgebra

section ActualCoveredCoordinates

open RealCoveringGroup
open scoped ContDiff Manifold Matrix.Norms.Operator SpecialOrthogonalCayley

variable {n : ℕ} {R F W : Type*}
  [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [T2Space R]
  [AddCommGroup F] [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℂ F] [AddCommGroup W] [Module ℂ W]

local instance rightConverseActualFEndAlgebra : Algebra ℝ (Module.End ℂ F) :=
  Module.End.instAlgebra ℝ ℂ F

local notation "J" => Fin (n + 1)
local notation "U" => (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iᵣ" => 𝓘(ℝ, ↥S)
local notation "Q₋" => QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ))

private local instance : Algebra ℝ (Module.End ℂ W) := Algebra.compHom _ Complex.ofRealHom

variable [TopologicalSpace (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]
  [IsModuleTopology ℝ (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]
  (C : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) R)
  (hp : IsCoveringMap (C.proj : R → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))
  (E : R ≃ₜ* spinGroup
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))
  (hx : ∀ r, (C.proj r).val = LinearMap.toMatrixAlgEquiv'
    (spinVectorAction (QuadraticMap.weightedSumSquares ℝ
      (fun _ : Fin (n + 1) ↦ (-1 : ℝ))) (E r) : Module.End ℝ (Fin (n + 1) → ℝ)))
  (Φ : letI : Algebra ℝ (Module.End ℂ F) := Module.End.instAlgebra ℝ ℂ F
    CliffordAlgebra.even (QuadraticMap.weightedSumSquares ℝ
      (fun _ : Fin (n + 1) ↦ (-1 : ℝ))) →ₐ[ℝ] Module.End ℂ F)

local instance rightConverseCoordinateRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

include hx in
set_option backward.isDefEq.respectTransparency false in
/-- The actual half-turn of the compact even Clifford representation is
the image of the oriented even coordinate bivector. -/
theorem typeBRightEvenCliffordCompact_halfTurn (e : U) :
    evenCliffordCompactRepresentation (-1) E Φ
        (typeACoveredCompactPlaneRotation C hp e Real.pi) =
      Φ (typeBRightEvenCliffordBivector (e (.inl 0)) (e (.inl 1))) := by
  have hij : e (.inl 0) ≠ e (.inl 1) := fun h ↦ (by decide : (0 : Fin 2) ≠ 1)
    (Sum.inl.inj (e.injective h))
  change Φ (evenCliffordSpinInclusion
    (E (typeACoveredCompactPlaneRotation C hp e Real.pi))) = _
  apply congrArg Φ
  apply Subtype.ext
  change (E (typeACoveredCompactPlaneRotation C hp e Real.pi) : CliffordAlgebra Q₋) =
    (typeBRightEvenCliffordBivector (e (.inl 0)) (e (.inl 1)) : CliffordAlgebra Q₋)
  rw [typeBCoveredCompactPlaneRotation_pi_clifford C hp E hx,
    typeBRightEvenCliffordBivector_val hij]

include hx in
set_option backward.isDefEq.respectTransparency false in
/-- The actual quarter action is the half-angle polynomial in the
represented oriented bivector, on the given compact cover. -/
theorem typeBRightEvenCliffordCompact_quarter (e : U) :
    evenCliffordCompactRepresentation (-1) E Φ
        (typeACoveredCompactPlaneRotation C hp e (Real.pi / 2)) =
      (Real.sqrt 2 / 2 : ℝ) •
        (1 + Φ (typeBRightEvenCliffordBivector (e (.inl 0)) (e (.inl 1)))) := by
  have h := evenCliffordCompact_rotation (-1) C hp E Φ (Or.inr rfl) hx e (Real.pi / 2)
  rw [show (Real.pi / 2) / 2 = Real.pi / 4 by ring,
    Real.cos_pi_div_four, Real.sin_pi_div_four,
    typeBRightEvenCliffordCompact_halfTurn C hp E hx Φ e] at h
  simpa only [smul_add] using h

include C E Φ in
/-- The actual finite-normalizer tensor representation for the right
Clifford inducing action and the specified permutation factor. -/
def typeBRightConverseNormalizerRepresentation
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (Equiv.Perm J) V) :
    Representation ℂ (typeBRightCompactNormalizer C) (V ⊗[ℂ] F) :=
  Representation.tprod (σ.comp (typeBRightCompactNormalizerPermutation C))
    ((evenCliffordCompactRepresentation (-1) E Φ).comp
      (typeBRightCompactNormalizer C).subtype)

include hx in
set_option backward.isDefEq.respectTransparency false in
/-- On an actual lifted coordinate quarter rotation, the actual finite
normalizer tensor has the required Weyl involution times half-angle action. -/
theorem typeBRightConverseNormalizer_quarter
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (Equiv.Perm J) V) (e : U)
    (q : typeBRightCompactNormalizer C)
    (hq : q.val = typeACoveredCompactPlaneRotation C hp e (Real.pi / 2))
    (hperm : typeBRightCompactNormalizerPermutation C q =
      Equiv.swap (e (.inl 0)) (e (.inl 1))) :
    typeBRightConverseNormalizerRepresentation C E Φ σ q =
      ((Real.sqrt 2 : ℂ) / 2) •
        ((σ (Equiv.swap (e (.inl 0)) (e (.inl 1)))).rTensor F *
          (1 + (Φ (typeBRightEvenCliffordBivector
            (e (.inl 0)) (e (.inl 1)))).lTensor V)) := by
  have hscalar : (algebraMap ℝ ℂ) (Real.sqrt 2 / 2) = (Real.sqrt 2 : ℂ) / 2 := by simp
  have hquarter : evenCliffordCompactRepresentation (-1) E Φ
      (typeACoveredCompactPlaneRotation C hp e (Real.pi / 2)) =
      ((Real.sqrt 2 : ℂ) / 2) •
        (1 + Φ (typeBRightEvenCliffordBivector (e (.inl 0)) (e (.inl 1)))) := by
    rw [typeBRightEvenCliffordCompact_quarter C hp E hx Φ e,
      ← IsScalarTower.algebraMap_smul ℂ (Real.sqrt 2 / 2), hscalar]
  apply TensorProduct.ext'
  intro v f
  change (σ (typeBRightCompactNormalizerPermutation C q) v) ⊗ₜ[ℂ]
    (evenCliffordCompactRepresentation (-1) E Φ q.val f) = _
  rw [hq, hquarter, hperm]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, Module.End.one_apply,
    Module.End.mul_apply, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
    TensorProduct.tmul_smul, TensorProduct.tmul_add, map_add]

include hx in
set_option backward.isDefEq.respectTransparency false in
/-- The actual finite-normalizer quarter operator recovers exactly the
prescribed infinitesimal Clifford tensor operator by the petite polynomial. -/
theorem typeBRightConverseNormalizer_quarter_polynomial
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (Equiv.Perm J) V) (e : U)
    (q : typeBRightCompactNormalizer C)
    (hq : q.val = typeACoveredCompactPlaneRotation C hp e (Real.pi / 2))
    (hperm : typeBRightCompactNormalizerPermutation C q =
      Equiv.swap (e (.inl 0)) (e (.inl 1))) :
    petiteQuarterDifferentialOperator
        ((typeBRightConverseNormalizerRepresentation C E Φ σ).asGroupHom q) =
      typeBRightConverseTensorCoordinate Φ σ (e (.inl 0)) (e (.inl 1)) := by
  let a := Φ (typeBRightEvenCliffordBivector (e (.inl 0)) (e (.inl 1)))
  let s := σ (Equiv.swap (e (.inl 0)) (e (.inl 1)))
  let A := a.lTensor V
  let S₀ := s.rTensor F
  have hij : e (.inl 0) ≠ e (.inl 1) := fun h ↦ (by decide : (0 : Fin 2) ≠ 1)
    (Sum.inl.inj (e.injective h))
  have ha : a * a = -1 := by
    dsimp only [a]
    rw [← map_mul, typeBRightEvenCliffordBivector_sq hij, map_neg, map_one]
  have hA : A * A = -1 := by
    change a.lTensor V * a.lTensor V = -1
    rw [← LinearMap.lTensor_mul, ha, LinearMap.lTensor_neg]
    exact congrArg (fun x : Module.End ℂ (V ⊗[ℂ] F) ↦ -x) (LinearMap.lTensor_id V F)
  have hs : s * s = 1 := by
    change σ (Equiv.swap (e (.inl 0)) (e (.inl 1))) *
      σ (Equiv.swap (e (.inl 0)) (e (.inl 1))) = 1
    rw [← map_mul, Equiv.swap_mul_self, map_one]
  have hS : S₀ * S₀ = 1 := by
    change s.rTensor F * s.rTensor F = 1
    rw [← LinearMap.rTensor_mul, hs]
    exact LinearMap.rTensor_id F V
  have hAS : Commute A S₀ := rightConverse_tensor_commute a s
  have hτ := typeBRightConverseNormalizer_quarter C hp E hx Φ σ e q hq hperm
  change petiteQuarterDifferentialOperator
    ((typeBRightConverseNormalizerRepresentation C E Φ σ).asGroupHom q) =
    A * (S₀ - (1 / 2 : ℂ) • 1)
  exact petite_quarter_expression_of_tensor_factors A S₀
    ((typeBRightConverseNormalizerRepresentation C E Φ σ).asGroupHom q) hA hS hAS hτ

set_option backward.isDefEq.respectTransparency false in
/-- A skew-coordinate Lie prescription gives the corresponding Lie action
on the actual tangent Lie algebra of the given compact double cover. The
four-term bracket condition is to be supplied by the two-row tensor proof. -/
theorem exists_typeBRightCompactCoordinate_lieHom
    (T : J → J → Module.End ℂ W) (hneg : ∀ i j, T j i = -T i j)
    (hbracket : ∀ i j k l, ⁅T i j, T k l⁆ =
      (if j = k then T i l else 0) - (if j = l then T i k else 0) -
        (if i = k then T j l else 0) + (if i = l then T j k else 0)) :
    letI := typeACoveredCompactChartedSpace C hp
    letI := typeACoveredCompactLieGroup C hp
    ∃ L : GroupLieAlgebra Iᵣ R →ₗ⁅ℝ⁆ Module.End ℂ W, ∀ e : U,
      L (rootCompactGenerator (I := Iᵣ) (typeACoveredCompactPlaneRotation C hp e)
        (typeACoveredCompactPlaneRotation_zero C hp e)) = T (e (.inl 0)) (e (.inl 1)) := by
  letI := typeACoveredCompactChartedSpace C hp
  letI := typeACoveredCompactLieGroup C hp
  obtain ⟨L, hL, _⟩ := existsUnique_typeBRightSkewCoordinate_lieHom T hneg hbracket
  obtain ⟨d, hd⟩ := exists_typeBCoveredCompact_realLieEquiv_with_planes C hp
  refine ⟨L.comp d.toLieHom, fun e ↦ ?_⟩
  have he : d (rootCompactGenerator (I := Iᵣ) (typeACoveredCompactPlaneRotation C hp e)
      (typeACoveredCompactPlaneRotation_zero C hp e)) =
      typeBRightSkewCoordinate (e (.inl 0)) (e (.inl 1)) := Subtype.ext (hd e)
  change L (d _) = _
  rw [he, hL]

set_option backward.isDefEq.respectTransparency false in
/-- Every two-row factor with an actual even Clifford inducing action
defines the required infinitesimal action on the actual right compact
cover. All actual plane tangents receive the prescribed tensor operator. -/
theorem exists_typeBRightCompactConverse_twoRow_lieHom (k : ℕ) :
    letI := typeACoveredCompactChartedSpace C hp
    letI := typeACoveredCompactLieGroup C hp
    ∃ L : GroupLieAlgebra Iᵣ R →ₗ⁅ℝ⁆
        Module.End ℂ ((typeATwoRowFDRep n k) ⊗[ℂ] F), ∀ e : U,
      L (rootCompactGenerator (I := Iᵣ) (typeACoveredCompactPlaneRotation C hp e)
        (typeACoveredCompactPlaneRotation_zero C hp e)) =
      typeBRightConverseTensorCoordinate Φ (typeATwoRowFDRep n k).ρ
        (e (.inl 0)) (e (.inl 1)) := by
  letI := typeACoveredCompactChartedSpace C hp
  letI := typeACoveredCompactLieGroup C hp
  exact exists_typeBRightCompactCoordinate_lieHom C hp
    (typeBRightConverseTensorCoordinate Φ (typeATwoRowFDRep n k).ρ)
    (typeBRightConverseTensorCoordinate_reverse Φ (typeATwoRowFDRep n k).ρ)
    (typeBRightConverseTensorCoordinate_bracket Φ (typeATwoRowFDRep n k).ρ
      (typeBRightTwoRow_excludesTripleSign n k))

/-- The actual projected matrix of every right compact normalizer element
has signed columns for its specified coordinate permutation. -/
theorem exists_typeBRightCompactNormalizer_signedColumns
    (g : typeBRightCompactNormalizer C) :
    ∃ d : J → ℤˣ, ∀ i j, (C.proj g.val).val i j =
      if i = typeBRightCompactNormalizerPermutation C g j then ((d j : ℤ) : ℝ) else 0 := by
  obtain ⟨d, hd⟩ := typeACompactNormalizerPermutation_entries
    (typeBRightCompactMatrixNormalizerProjection C g)
  refine ⟨d, ?_⟩
  change ∀ i j, (C.proj g.val).val i j =
    if i = typeBRightCompactNormalizerPermutation C g j then ((d j : ℤ) : ℝ) else 0 at hd
  exact hd

include hx in
/-- The actual compatible spin action has the same signed coordinate
columns as the matrix projection of the given normalizer element. -/
theorem typeBRightCompactNormalizer_spin_signedCoordinates
    (g : typeBRightCompactNormalizer C) (d : J → ℤˣ)
    (hd : ∀ i j, (C.proj g.val).val i j =
      if i = typeBRightCompactNormalizerPermutation C g j then ((d j : ℤ) : ℝ) else 0) :
    ∀ i, (spinVectorAction Q₋ (E g.val) : Module.End ℝ (J → ℝ)) (Pi.basisFun ℝ J i) =
      ((d i : ℤ) : ℝ) • Pi.basisFun ℝ J (typeBRightCompactNormalizerPermutation C g i) := by
  intro i
  funext k
  have hk := congrArg (fun M : Matrix J J ℝ ↦ M k i) (hx g.val)
  rw [LinearMap.toMatrixAlgEquiv'_apply, ← Pi.basisFun_apply ℝ J i] at hk
  calc
    _ = (C.proj g.val).val k i := hk.symm
    _ = _ := hd k i
    _ = _ := by simp [Pi.basisFun_apply, Pi.smul_apply, Pi.single_apply, eq_comm]

include hx in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- The actual normalizer tensor intertwines each prescribed coordinate
operator with its signed permutation image. This includes all lifts of
each monomial matrix and therefore retains the full finite normalizer. -/
theorem typeBRightConverseNormalizer_intertwines_coordinate
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (Equiv.Perm J) V)
    (g : typeBRightCompactNormalizer C) (d : J → ℤˣ)
    (hd : ∀ i j, (C.proj g.val).val i j =
      if i = typeBRightCompactNormalizerPermutation C g j then ((d j : ℤ) : ℝ) else 0)
    (i j : J) :
    typeBRightConverseNormalizerRepresentation C E Φ σ g *
        typeBRightConverseTensorCoordinate Φ σ i j =
      (((d i : ℤ) : ℝ) * ((d j : ℤ) : ℝ)) •
        (typeBRightConverseTensorCoordinate Φ σ
          (typeBRightCompactNormalizerPermutation C g i)
          (typeBRightCompactNormalizerPermutation C g j) *
            typeBRightConverseNormalizerRepresentation C E Φ σ g) := by
  letI : Module ℝ V := Module.restrictScalars ℝ ℂ _
  letI : IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ _
  letI : Module ℝ (V ⊗[ℂ] F) := Module.restrictScalars ℝ ℂ _
  letI : IsScalarTower ℝ ℂ (V ⊗[ℂ] F) := IsScalarTower.restrictScalars ℝ ℂ _
  let π := typeBRightCompactNormalizerPermutation C g
  let m := evenCliffordCompactRepresentation (-1) E Φ g.val
  let a := Φ (typeBRightEvenCliffordBivector i j)
  let b := Φ (typeBRightEvenCliffordBivector (π i) (π j))
  let ε : ℝ := ((d i : ℤ) : ℝ) * ((d j : ℤ) : ℝ)
  have hcoord := typeBRightCompactNormalizer_spin_signedCoordinates C E hx g d hd
  have hF : m * a = ε • (b * m) := by
    change Φ (evenCliffordSpinInclusion (E g.val)) *
        Φ (typeBRightEvenCliffordBivector i j) =
      ε • (Φ (typeBRightEvenCliffordBivector (π i) (π j)) *
        Φ (evenCliffordSpinInclusion (E g.val)))
    simpa only [map_mul, map_smul] using congrArg Φ
      (typeBRightEvenCliffordBivector_intertwines_signedCoordinates (E g.val) π d hcoord i j)
  have hperm : π * Equiv.swap i j = Equiv.swap (π i) (π j) * π := by
    exact Equiv.mul_swap_eq_swap_mul π i j
  have hS : σ π * σ (Equiv.swap i j) = σ (Equiv.swap (π i) (π j)) * σ π := by
    simpa only [map_mul] using congrArg σ hperm
  have hFp (f : F) : m (a f) = ε • b (m f) := by
    simpa only [Module.End.mul_apply, LinearMap.smul_apply] using LinearMap.congr_fun hF f
  have hSp (v : V) : σ π (σ (Equiv.swap i j) v) =
      σ (Equiv.swap (π i) (π j)) (σ π v) :=
    LinearMap.congr_fun hS v
  apply TensorProduct.ext'
  intro v f
  change (TensorProduct.map (σ π) m)
      (((a.lTensor V) * ((σ (Equiv.swap i j)).rTensor F - (1 / 2 : ℂ) • 1))
        (v ⊗ₜ[ℂ] f)) =
    ε • (((b.lTensor V) * ((σ (Equiv.swap (π i) (π j))).rTensor F -
      (1 / 2 : ℂ) • 1)) ((TensorProduct.map (σ π) m) (v ⊗ₜ[ℂ] f)))
  simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    Module.End.one_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
    TensorProduct.map_tmul, map_sub, map_smul]
  rw [hSp, hFp]
  dsimp only [ε]
  rcases Int.units_eq_one_or (d i) with hdi | hdi <;>
    rcases Int.units_eq_one_or (d j) with hdj | hdj <;>
    norm_num [hdi, hdj, TensorProduct.tmul_neg, smul_sub, smul_neg]

include hx in
set_option backward.isDefEq.respectTransparency false in
/-- For every two-row factor, the actual orthogonal Lie action is
equivariant for every element of the full finite right normalizer. The
source action is conjugation by its actual projected orthogonal matrix. -/
theorem exists_typeBRightCompactConverse_twoRow_equivariant_lieHom (k : ℕ) :
    ∃ L : LieAlgebra.Orthogonal.so J ℝ →ₗ⁅ℝ⁆
        Module.End ℂ ((typeATwoRowFDRep n k) ⊗[ℂ] F),
      (∀ i j, L (typeBRightSkewCoordinate i j) =
        typeBRightConverseTensorCoordinate Φ (typeATwoRowFDRep n k).ρ i j) ∧
      ∀ (g : typeBRightCompactNormalizer C) (X : LieAlgebra.Orthogonal.so J ℝ),
        typeBRightConverseNormalizerRepresentation C E Φ (typeATwoRowFDRep n k).ρ g * L X =
          L (typeBRightSkewSandwich (C.proj g.val).val X) *
            typeBRightConverseNormalizerRepresentation C E Φ (typeATwoRowFDRep n k).ρ g := by
  obtain ⟨L, hL, _⟩ := existsUnique_typeBRightConverseTensor_lieHom
    Φ (typeATwoRowFDRep n k).ρ (typeBRightTwoRow_excludesTripleSign n k)
  refine ⟨L, hL, fun g X ↦ ?_⟩
  obtain ⟨d, hd⟩ := exists_typeBRightCompactNormalizer_signedColumns C g
  have hcoord (i j : J) :
      typeBRightConverseNormalizerRepresentation C E Φ (typeATwoRowFDRep n k).ρ g *
          L (typeBRightSkewCoordinate i j) =
        (((d i : ℤ) : ℝ) * ((d j : ℤ) : ℝ)) •
          (L (typeBRightSkewCoordinate (typeBRightCompactNormalizerPermutation C g i)
            (typeBRightCompactNormalizerPermutation C g j)) *
              typeBRightConverseNormalizerRepresentation C E Φ (typeATwoRowFDRep n k).ρ g) := by
    rw [hL, hL]
    exact typeBRightConverseNormalizer_intertwines_coordinate
      C E hx Φ (typeATwoRowFDRep n k).ρ g d hd i j
  exact typeBRightSkew_lieHom_equivariant_of_coordinates L
    (typeBRightConverseNormalizerRepresentation C E Φ (typeATwoRowFDRep n k).ρ g)
    (C.proj g.val).val (typeBRightCompactNormalizerPermutation C g) d hd hcoord X

end ActualCoveredCoordinates

end Langlands.RealCoveringGroups
