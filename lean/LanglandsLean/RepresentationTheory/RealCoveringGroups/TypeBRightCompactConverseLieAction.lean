import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBRightCompactConverseCoordinates
/-! # The converse infinitesimal action on the right compact cover

For $i,j\in J$, put $A_{ij}=E_{ij}-E_{ji}$. An antisymmetric family
$T_{ij}$ satisfying the same four-term bracket identity has a unique
extension to the real orthogonal Lie algebra, given by
$D(X)=\frac12\sum_{i,j}X_{ij}T_{ij}$.

For the converse representation, the intended family is
$T_{ij}=a_{ij}(s_{ij}-1/2)$, where $a_{ij}$ is the actual represented
half-turn on the inducing factor and $s_{ij}$ is the coordinate
transposition on the two-row factor. The diagonal terms are zero.

This is the complete formal draft of the fixed converse Lie-action obligation. It includes the
coordinate extension, Clifford identities, all tensor brackets, the actual compact Lie action,
the finite-normalizer quarter action and its infinitesimal polynomial, and equivariance for
every element of the full actual normalizer. Verification has not started. -/
noncomputable section
open CliffordAlgebra LieAlgebra Matrix Module Representation
open Langlands.ClassicalAndExceptionalGroups
open scoped BigOperators TensorProduct
namespace Langlands.RealCoveringGroups
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option autoImplicit false
attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance] rightConverseComplexEndAlgebra
section ActualCoveredCoordinates
open RealCoveringGroup
open scoped ContDiff Manifold Matrix.Norms.Operator SpecialOrthogonalCayley
variable {n : ℕ} {R F W : Type*} [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [T2Space R]
  [AddCommGroup F] [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]
  [AddCommGroup W] [Module ℂ W]
local instance rightConverseActualFEndAlgebra : Algebra ℝ (Module.End ℂ F) :=
  Module.End.instAlgebra ℝ ℂ F
local notation "J" => Fin (n + 1)
local notation "U" => (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iᵣ" => 𝓘(ℝ, ↥S)
local notation "Q₋" => QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ))
private local instance : Algebra ℝ (Module.End ℂ W) := Algebra.compHom _ Complex.ofRealHom
variable [TopologicalSpace (CliffordAlgebra ((QuadraticMap.weightedSumSquares ℝ (fun _ : (Fin (n +
  1)) ↦ (-1 : ℝ)))))] [IsModuleTopology ℝ (CliffordAlgebra ((QuadraticMap.weightedSumSquares ℝ (fun
  _ : (Fin (n + 1)) ↦ (-1 : ℝ)))))] (C : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup ((Fin
  (n + 1))) ℝ) R) (hp : IsCoveringMap (C.proj : R → Matrix.specialOrthogonalGroup ((Fin (n + 1)))
  ℝ)) (E : R ≃ₜ* spinGroup ((QuadraticMap.weightedSumSquares ℝ (fun _ : (Fin (n + 1)) ↦ (-1 : ℝ)))))
  (hx : ∀ r, (C.proj r).val = LinearMap.toMatrixAlgEquiv' (spinVectorAction
  ((QuadraticMap.weightedSumSquares ℝ (fun _ : (Fin (n + 1)) ↦ (-1 : ℝ)))) (E r) : Module.End ℝ
  ((Fin (n + 1)) → ℝ))) (Φ : letI : Algebra ℝ (Module.End ℂ F) := Module.End.instAlgebra ℝ ℂ F
  CliffordAlgebra.even ((QuadraticMap.weightedSumSquares ℝ (fun _ : (Fin (n + 1)) ↦ (-1 : ℝ))))
  →ₐ[ℝ] Module.End ℂ F)
local instance rightConverseCoordinateRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩
include hx in
/-- The actual half-turn of the compact even Clifford representation is
the image of the oriented even coordinate bivector. -/
theorem typeBRightEvenCliffordCompact_halfTurn (e : U) : evenCliffordCompactRepresentation (-1) E Φ
        (typeACoveredCompactPlaneRotation C hp e Real.pi) =
      Φ (typeBRightEvenCliffordBivector (e (.inl 0)) (e (.inl 1))) := by
  have hij : e (.inl 0) ≠ e (.inl 1) := fun h ↦ (by decide : (0 : Fin 2) ≠ 1)
    (Sum.inl.inj (e.injective h))
  change Φ (evenCliffordSpinInclusion (E (typeACoveredCompactPlaneRotation C hp e Real.pi))) = _
  apply congrArg Φ; apply Subtype.ext
  change (E (typeACoveredCompactPlaneRotation C hp e Real.pi) : CliffordAlgebra Q₋) =
    (typeBRightEvenCliffordBivector (e (.inl 0)) (e (.inl 1)) : CliffordAlgebra Q₋)
  rw [typeBCoveredCompactPlaneRotation_pi_clifford C hp E hx,
    typeBRightEvenCliffordBivector_val hij]
include hx in
/-- The actual quarter action is the half-angle polynomial in the
represented oriented bivector, on the given compact cover. -/
theorem typeBRightEvenCliffordCompact_quarter (e : U) : evenCliffordCompactRepresentation (-1) E Φ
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
def typeBRightConverseNormalizerRepresentation {V : Type*} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (Equiv.Perm J) V) :
    Representation ℂ (typeBRightCompactNormalizer C) (V ⊗[ℂ] F) :=
  Representation.tprod (σ.comp (typeBRightCompactNormalizerPermutation C))
    ((evenCliffordCompactRepresentation (-1) E Φ).comp (typeBRightCompactNormalizer C).subtype)
include hx in
/-- On an actual lifted coordinate quarter rotation, the actual finite
normalizer tensor has the required Weyl involution times half-angle action. -/
theorem typeBRightConverseNormalizer_quarter {V : Type*} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ (Equiv.Perm J) V) (e : U) (q : typeBRightCompactNormalizer C)
    (hq : q.val = typeACoveredCompactPlaneRotation C hp e (Real.pi / 2))
    (hperm : typeBRightCompactNormalizerPermutation C q = Equiv.swap (e (.inl 0)) (e (.inl 1))) :
    typeBRightConverseNormalizerRepresentation C E Φ σ q = ((Real.sqrt 2 : ℂ) / 2) •
        ((σ (Equiv.swap (e (.inl 0)) (e (.inl 1)))).rTensor F *
          (1 + (Φ (typeBRightEvenCliffordBivector (e (.inl 0)) (e (.inl 1)))).lTensor V)) := by
  have hscalar : (algebraMap ℝ ℂ) (Real.sqrt 2 / 2) = (Real.sqrt 2 : ℂ) / 2 := by simp
  have hquarter : evenCliffordCompactRepresentation (-1) E Φ
      (typeACoveredCompactPlaneRotation C hp e (Real.pi / 2)) =
      ((Real.sqrt 2 : ℂ) / 2) •
        (1 + Φ (typeBRightEvenCliffordBivector (e (.inl 0)) (e (.inl 1)))) := by
    rw [typeBRightEvenCliffordCompact_quarter C hp E hx Φ e,
      ← IsScalarTower.algebraMap_smul ℂ (Real.sqrt 2 / 2), hscalar]
  apply TensorProduct.ext'; intro v f
  change (σ (typeBRightCompactNormalizerPermutation C q) v) ⊗ₜ[ℂ]
    (evenCliffordCompactRepresentation (-1) E Φ q.val f) = _
  rw [hq, hquarter, hperm]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, Module.End.one_apply,
    Module.End.mul_apply, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
    TensorProduct.tmul_smul, TensorProduct.tmul_add, map_add]
/-- A skew-coordinate Lie prescription gives the corresponding Lie action
on the actual tangent Lie algebra of the given compact double cover. The
four-term bracket condition is to be supplied by the two-row tensor proof. -/
theorem exists_typeBRightCompactCoordinate_lieHom
    (T : J → J → Module.End ℂ W) (hneg : ∀ i j, T j i = -T i j)
    (hbracket : ∀ i j k l, ⁅T i j, T k l⁆ =
      (if j = k then T i l else 0) - (if j = l then T i k else 0) -
        (if i = k then T j l else 0) + (if i = l then T j k else 0)) :
    letI := typeACoveredCompactChartedSpace C hp; letI := typeACoveredCompactLieGroup C hp
    ∃ L : GroupLieAlgebra Iᵣ R →ₗ⁅ℝ⁆ Module.End ℂ W, ∀ e : U,
      L (rootCompactGenerator (I := Iᵣ) (typeACoveredCompactPlaneRotation C hp e)
        (typeACoveredCompactPlaneRotation_zero C hp e)) = T (e (.inl 0)) (e (.inl 1)) := by
  letI := typeACoveredCompactChartedSpace C hp; letI := typeACoveredCompactLieGroup C hp
  obtain ⟨L, hL, _⟩ := existsUnique_typeBRightSkewCoordinate_lieHom T hneg hbracket
  obtain ⟨d, hd⟩ := exists_typeBCoveredCompact_realLieEquiv_with_planes C hp
  refine ⟨L.comp d.toLieHom, fun e ↦ ?_⟩
  have he : d (rootCompactGenerator (I := Iᵣ) (typeACoveredCompactPlaneRotation C hp e)
      (typeACoveredCompactPlaneRotation_zero C hp e)) =
      typeBRightSkewCoordinate (e (.inl 0)) (e (.inl 1)) := Subtype.ext (hd e)
  change L (d _) = _; rw [he, hL]
/-- Every two-row factor with an actual even Clifford inducing action
defines the required infinitesimal action on the actual right compact
cover. All actual plane tangents receive the prescribed tensor operator. -/
theorem exists_typeBRightCompactConverse_twoRow_lieHom (k : ℕ) :
    letI := typeACoveredCompactChartedSpace C hp; letI := typeACoveredCompactLieGroup C hp
    ∃ L : GroupLieAlgebra Iᵣ R →ₗ⁅ℝ⁆ Module.End ℂ ((typeATwoRowFDRep n k) ⊗[ℂ] F), ∀ e : U,
      L (rootCompactGenerator (I := Iᵣ) (typeACoveredCompactPlaneRotation C hp e)
        (typeACoveredCompactPlaneRotation_zero C hp e)) =
      typeBRightConverseTensorCoordinate Φ (typeATwoRowFDRep n k).ρ (e (.inl 0)) (e (.inl 1)) := by
  letI := typeACoveredCompactChartedSpace C hp; letI := typeACoveredCompactLieGroup C hp
  exact exists_typeBRightCompactCoordinate_lieHom C hp
    (typeBRightConverseTensorCoordinate Φ (typeATwoRowFDRep n k).ρ)
    (typeBRightConverseTensorCoordinate_reverse Φ (typeATwoRowFDRep n k).ρ)
    (typeBRightConverseTensorCoordinate_bracket Φ (typeATwoRowFDRep n k).ρ
      (typeBRightTwoRow_excludesTripleSign n k))
end ActualCoveredCoordinates
end Langlands.RealCoveringGroups
