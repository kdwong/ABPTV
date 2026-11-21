import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalExteriorPrescribedWeights

/-! # The compact highest weights in the exterior row of ABPTV Table 4 -/

noncomputable section

open Matrix Module Representation Set
open scoped ContDiff Manifold Matrix.Norms.Operator TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {n : ℕ}

local notation "J" => Fin (n+1)
local notation "P" => Fin ((n+1)/2)
local notation "a" => typeAConsecutivePairIndex (n := n)
local notation "SO" => (Matrix.specialOrthogonalGroup J ℝ : Type)
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iₛ" => 𝓘(ℝ, ↥S)
local notation "𝔨" => GroupLieAlgebra Iₛ SO
local notation "E[" k "]" => (⋀[ℂ]^k (J → ℂ))
local notation "V[" k "]" => (E[k] ⊗[ℂ] E[0])

local instance typeDHighestExteriorAddGroup (k : ℕ) : AddCommGroup V[k] :=
  Module.addCommMonoidToAddCommGroup ℂ
local instance typeDHighestExteriorModuleReal (k : ℕ) : Module ℝ V[k] :=
  Module.restrictScalars ℝ ℂ _
local instance typeDHighestExteriorScalarTower (k : ℕ) : IsScalarTower ℝ ℂ V[k] :=
  IsScalarTower.restrictScalars ℝ ℂ _
local instance typeDHighestExteriorLieGroup : LieGroup Iₛ (minSmoothness ℝ 3) SO :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

def typeDExteriorCoordinateAction (n : ℕ) :
    Matrix.specialOrthogonalGroup (Fin (n+1)) ℝ →* Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  (algebraMap ℝ ℂ).mapMatrix.toMonoidHom.comp (Matrix.specialOrthogonalGroup _ ℝ).subtype

local notation "ρ[" k "]" => matrixExteriorTensorOfDegrees (typeDExteriorCoordinateAction n) (typeDExteriorCoordinateAction n) k 0

theorem typeDExterior_smooth_with_degree_zero (k : ℕ) :
    IsSmoothFiniteRepresentation (I := Iₛ) inferInstance ρ[k] := by
  have he (i j : J) : ContMDiff Iₛ 𝓘(ℝ, ℂ) ∞ (fun g : SO ↦ typeDExteriorCoordinateAction n g i j) :=
    Complex.ofRealCLM.contDiff.contMDiff.comp (contMDiff_specialOrthogonalCayley_entry i j)
  exact isSmoothFiniteRepresentation_matrixExteriorTensorOfDegrees _ _ k 0 inferInstance he he

/-- In middle degree a diagonal sign change intertwines the Hodge operator
with its product by the determinant of the sign change. In particular,
reversing the orientation of one plane exchanges the Hodge eigenspaces. -/
theorem orthogonalHodgeOperator_exteriorPower_signDiagonal (k : ℕ)
    (hk : k+k = Fintype.card J) (d : J → ℤˣ) :
    let R := exteriorPower.map k (Matrix.diagonal (fun i ↦ ((d i : ℤ) : ℂ))).toLin'
    (orthogonalHodgeOperator (ι := J) k).comp R = subsetSign d Finset.univ • R.comp (orthogonalHodgeOperator (ι := J) k) := by
  exact orthogonalHodgeOperator_exteriorPower_signDiagonal_reindex k hk d

set_option maxHeartbeats 1650000 in
/-- The asserted exterior highest weight occurs on a unique weight line.
The second tensor factor is the trivial exterior power of degree zero. -/
theorem exists_orthogonalExterior_prescribed_highestWeight_line
    (k : ℕ) (hk : k ≤ (n+1)/2) :
    ∃ (opp : J → J) (ho : Function.Involutive opp) (p : P ↪ J) (h : J → ℝ)
      (φ : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp))
      (e : P → (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J),
      (∀ i, e i (.inl 0) = (a i).castSucc ∧ e i (.inl 1) = (a i).succ) ∧
      StrictAnti (h ∘ p) ∧ (∀ x, h (opp x) = -h x) ∧ Function.Injective h ∧
      (∀ i, φ (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₛ) (typeACompactPlaneRotation (e i))
        (typeACompactPlaneRotation_zero (e i))) = orthogonalPairingRootVector opp ho (p i) (p i)) ∧
      let D := (complexifiedFiniteRepresentationLieHom inferInstance ρ[k]
        (typeDExterior_smooth_with_degree_zero k)).comp φ.symm.toLieHom
      ∀ negativeLast : Bool, (2 * ((n+1)/2) + 1 = n+1 → negativeLast = false) →
        let w := orthogonalExteriorHighestWeight k negativeLast
        ∃ v : V[k], v ≠ 0 ∧
          (∀ i, D (orthogonalPairingRootVector opp ho (p i) (p i)) v = (w i : ℂ) • v) ∧
          (∀ u, (∀ i, D (orthogonalPairingRootVector opp ho (p i) (p i)) u = (w i : ℂ) • u) →
            u ∈ ℂ ∙ v) ∧
          (∀ i j, h j < h i → D (orthogonalPairingRootVector opp ho i j) v = 0) ∧
          (k+k = Fintype.card J → ∃ c : ℂ, c*c = (-1 : ℂ)^k ∧
            TensorProduct.map (orthogonalHodgeOperator (ι := J) k) LinearMap.id v = c • v) := by
  exact exists_orthogonalExterior_prescribed_highestWeight_line_reindex (Equiv.refl J) k hk

set_option maxHeartbeats 2000000 in
/-- The Hodge eigenvalues on the two prescribed middle highest-weight lines
are opposite. The rotation on each consecutive plane fixes the orientation
used to assign the last highest-weight coordinate. -/
theorem orthogonalExterior_middle_highestWeight_hodge_sign
    (k : ℕ) (hmid : k+k = Fintype.card J)
    (e : P → (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J)
    (he : ∀ i, e i (.inl 0) = (a i).castSucc ∧ e i (.inl 1) = (a i).succ)
    (vPos vNeg : V[k]) (hvPos : vPos ≠ 0) (cPos cNeg : ℂ) :
    let T (i : P) := imaginaryFiniteRepresentationDifferential (I := Iₛ)
      inferInstance ρ[k] (typeDExterior_smooth_with_degree_zero k)
      (rootCompactGenerator (typeACompactPlaneRotation (e i)) (typeACompactPlaneRotation_zero (e i)))
    let H := TensorProduct.map (orthogonalHodgeOperator (ι := J) k)
      (LinearMap.id : E[0] →ₗ[ℂ] E[0])
    (∀ i, T i vPos = (orthogonalExteriorHighestWeight k false i : ℂ) • vPos) →
    (∀ u, (∀ i, T i u = (orthogonalExteriorHighestWeight k true i : ℂ) • u) → u ∈ ℂ ∙ vNeg) →
    H vPos = cPos • vPos → H vNeg = cNeg • vNeg → cNeg = -cPos := by
  exact orthogonalExterior_middle_highestWeight_hodge_sign_reindex
    (Equiv.refl J) k hmid e he vPos vNeg hvPos cPos cNeg

set_option maxHeartbeats 1600000 in
/-- The positive and negative middle highest weights occur in the Hodge
eigenspaces with the same phase and opposite signs. -/
theorem exists_orthogonalExterior_middle_highestWeight_hodge
    (k : ℕ) (hmid : k+k = Fintype.card J) :
    ∃ (opp : J → J) (ho : Function.Involutive opp) (p : P ↪ J) (h : J → ℝ)
      (φ : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp))
      (e : P → (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J) (c : ℂ),
      (∀ i, e i (.inl 0) = (a i).castSucc ∧ e i (.inl 1) = (a i).succ) ∧
      StrictAnti (h ∘ p) ∧ (∀ x, h (opp x) = -h x) ∧ Function.Injective h ∧
      (∀ i, φ (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₛ) (typeACompactPlaneRotation (e i))
        (typeACompactPlaneRotation_zero (e i))) = orthogonalPairingRootVector opp ho (p i) (p i)) ∧
      c*c = (-1 : ℂ)^k ∧
      let D := (complexifiedFiniteRepresentationLieHom inferInstance ρ[k]
        (typeDExterior_smooth_with_degree_zero k)).comp φ.symm.toLieHom
      ∀ negativeLast : Bool, ∃ v : V[k], v ≠ 0 ∧
        (∀ i, D (orthogonalPairingRootVector opp ho (p i) (p i)) v =
          (orthogonalExteriorHighestWeight k negativeLast i : ℂ) • v) ∧
        (∀ i j, h j < h i → D (orthogonalPairingRootVector opp ho i j) v = 0) ∧
        TensorProduct.map (orthogonalHodgeOperator (ι := J) k) LinearMap.id v =
          (if negativeLast then -c else c) • v := by
  exact exists_orthogonalExterior_middle_highestWeight_hodge_reindex (Equiv.refl J) k hmid

/-- The exterior representation with a degree-zero tensor factor is
canonically equivalent to the exterior representation alone. -/
def compactExteriorTrivialFactorEquiv (k : ℕ) :
    Representation.Equiv ρ[k] (compactExteriorPowerRepresentation (ι := J) k) := by
  let e := exteriorPower.zeroEquiv ℂ (J → ℂ)
  let F := (TensorProduct.congr (LinearEquiv.refl ℂ E[k]) e).trans (TensorProduct.rid ℂ E[k])
  refine Representation.Equiv.mk F (fun g ↦ ?_)
  apply TensorProduct.ext'
  intro x y
  let A := compactExteriorPowerRepresentation (ι := J) k g
  let B := matrixExteriorPowerRepresentation (typeDExteriorCoordinateAction n) 0 g
  have hB : e (B y) = e y :=
    LinearMap.congr_fun (exteriorPower.zeroEquiv_naturality (typeDExteriorCoordinateAction n g).toLin') y
  change F (A x ⊗ₜ[ℂ] B y) = A (F (x ⊗ₜ[ℂ] y))
  simp only [F, LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
    TensorProduct.rid_tmul, hB, map_smul]

/-- Removing the degree-zero factor commutes with the Hodge operator on the
other factor. -/
theorem compactExteriorTrivialFactorEquiv_hodge (k : ℕ) (x : V[k]) :
    compactExteriorTrivialFactorEquiv k
      (TensorProduct.map (orthogonalHodgeOperator (ι := J) k) LinearMap.id x) =
    orthogonalHodgeOperator k (compactExteriorTrivialFactorEquiv k x) := by
  let H := orthogonalHodgeOperator (ι := J) k
  let F := compactExteriorTrivialFactorEquiv (n := n) k
  have h : F.toLinearEquiv.toLinearMap.comp (TensorProduct.map H LinearMap.id) =
      H.comp F.toLinearEquiv.toLinearMap := by
    apply TensorProduct.ext'
    intro u v
    change F (H u ⊗ₜ[ℂ] v) = H (F (u ⊗ₜ[ℂ] v))
    change exteriorPower.zeroEquiv ℂ (J → ℂ) v • H u =
      H (exteriorPower.zeroEquiv ℂ (J → ℂ) v • u)
    rw [map_smul]
  exact LinearMap.congr_fun h x


end Langlands.RealCoveringGroups

