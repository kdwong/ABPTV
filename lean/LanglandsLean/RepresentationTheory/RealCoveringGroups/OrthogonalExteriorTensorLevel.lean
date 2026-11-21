import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorRotationLevel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalNegativeFactorLevel

/-! # Level of exterior tensors on the split orthogonal compact products -/

noncomputable section

open Matrix Module Set
open scoped BigOperators ContDiff Manifold Matrix.Norms.Operator TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley

variable {P Q U V : Type*} [Fintype P] [Fintype Q] [LinearOrder P] [LinearOrder Q]
  [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

local notation "SO[" J "]" => (Matrix.specialOrthogonalGroup J ℝ : Type _)
local notation "S₁" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so P ℝ)
local notation "S₂" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so Q ℝ)
local notation "W[" J "," j "]" => (⋀[ℂ]^j (J → ℂ))
local notation "K₁₂" => (SO[P] × SO[Q])
local notation "I₁₂" => (ModelWithCorners.prod 𝓘(ℝ, ↥S₁) 𝓘(ℝ, ↥S₂))

local instance orthogonalExteriorTensorRealModule (A : Type*) [AddCommGroup A] [Module ℂ A] : Module ℝ A :=
  Module.restrictScalars ℝ ℂ A

local instance orthogonalExteriorTensorScalarTower (A : Type*) [AddCommGroup A] [Module ℂ A] :
    IsScalarTower ℝ ℂ A :=
  IsScalarTower.restrictScalars ℝ ℂ A

private abbrev complexCoordinateAction (J : Type*) [Fintype J] [DecidableEq J] :
    SO[J] →* Matrix J J ℂ :=
  (algebraMap ℝ ℂ).mapMatrix.toMonoidHom.comp (Matrix.specialOrthogonalGroup J ℝ).subtype

/-- The tensor product of the two exterior-power actions of the compact factors.

Blueprint: unitary_shimura.orthogonal_exterior_tensor_level
-/
def orthogonalProductExteriorRepresentation (j k : ℕ) :
    Representation ℂ K₁₂ (W[P,j] ⊗[ℂ] W[Q,k]) :=
  Representation.tprod
    ((matrixExteriorPowerRepresentation (complexCoordinateAction P) j).comp (MonoidHom.fst _ _))
    ((matrixExteriorPowerRepresentation (complexCoordinateAction Q) k).comp (MonoidHom.snd _ _))

/-- The exterior tensor on the orthogonal product is smooth in the product Cayley atlas.

Blueprint: unitary_shimura.orthogonal_exterior_tensor_level
-/
theorem isSmoothFiniteRepresentation_orthogonalProductExterior (j k : ℕ) :
    IsSmoothFiniteRepresentation (K := K₁₂) (W := W[P,j] ⊗[ℂ] W[Q,k]) (I := I₁₂) inferInstance
      (orthogonalProductExteriorRepresentation (P := P) (Q := Q) j k) := by
  let F := (complexCoordinateAction P).comp (MonoidHom.fst SO[P] SO[Q])
  let G := (complexCoordinateAction Q).comp (MonoidHom.snd SO[P] SO[Q])
  have hF (a b : P) : ContMDiff I₁₂ 𝓘(ℝ, ℂ) ∞ (fun g : K₁₂ ↦ F g a b) :=
    Complex.ofRealCLM.contDiff.contMDiff.comp
      ((contMDiff_specialOrthogonalCayley_entry a b).comp contMDiff_fst)
  have hG (a b : Q) : ContMDiff I₁₂ 𝓘(ℝ, ℂ) ∞ (fun g : K₁₂ ↦ G g a b) :=
    Complex.ofRealCLM.contDiff.contMDiff.comp
      ((contMDiff_specialOrthogonalCayley_entry a b).comp contMDiff_snd)
  exact isSmoothFiniteRepresentation_tprod_matrixExteriorPowers F G j k inferInstance hF hG

private abbrev planeWeight {J : Type*} [DecidableEq J] (a b i : J) : ℤ :=
  (if i = a then 1 else 0) - (if i = b then 1 else 0)

private theorem scaled_planeRotation_coordinate_weights
    {J L : Type*} [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
    (e : Fin 2 ⊕ L ≃ J) :
    ∃ b : Basis J ℂ (J → ℂ), ∀ (d : ℤ) (t : ℝ) i,
      (complexCoordinateAction J (typeACompactPlaneRotation e ((d : ℝ) * t))).toLin' (b i) =
        Complex.exp (((d * planeWeight (e (.inl 0)) (e (.inl 1)) i : ℤ) : ℂ) *
          Complex.I * (t : ℂ)) • b i := by
  obtain ⟨b, hb⟩ := typeACompactPlaneRotation_coordinate_weights e
  refine ⟨b, fun d t i ↦ ?_⟩
  change ((typeACompactPlaneRotation e ((d : ℝ) * t)).val.map (algebraMap ℝ ℂ)).toLin' (b i) = _
  rw [hb, Complex.ofReal_mul, Complex.ofReal_intCast, Int.cast_mul]
  congr 2
  ring

private theorem norm_cast_le_two {m : ℤ} (hl : -2 ≤ m) (hu : m ≤ 2) : ‖(m : ℂ)‖ ≤ 2 := by
  rw [Complex.norm_intCast, abs_le]
  exact ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

private theorem sum_scaled_planeWeight {J : Type*} [LinearOrder J] (a b : J)
    {j : ℕ} (X : powersetCard J j) (d : ℤ) :
    (∑ i, d * planeWeight a b (powersetCard.ofFinEmbEquiv.symm X i)) =
      d * ∑ i, planeWeight a b (powersetCard.ofFinEmbEquiv.symm X i) :=
  (Finset.mul_sum _ _ _).symm

private theorem exterior_planeWeight_bounds {J : Type*} [LinearOrder J] (a b : J)
    {j : ℕ} (X : powersetCard J j) :
    let m := ∑ i, planeWeight a b (powersetCard.ofFinEmbEquiv.symm X i)
    (-1 : ℤ) ≤ m ∧ m ≤ 1 :=
  subset_planeWeight_bounds a b X

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- In either long-root orientation, the two exterior weights add to an integer in
the interval from minus two to two.

Blueprint: unitary_shimura.orthogonal_exterior_tensor_level
-/
theorem orthogonalProductExterior_pairedRotation_bound (j k : ℕ)
    (e : Fin 2 ⊕ U ≃ P) (f : Fin 2 ⊕ V ≃ Q) (d : ℝ) (hd : d = 1 ∨ d = -1) :
    ∀ z, (imaginaryFiniteRepresentationDifferential (K := K₁₂) (V := W[P,j] ⊗[ℂ] W[Q,k]) inferInstance
      (orthogonalProductExteriorRepresentation j k)
      (isSmoothFiniteRepresentation_orthogonalProductExterior j k)
      (rootCompactGenerator (I := I₁₂) (orthogonalPairedPlaneRotation e f d)
        (orthogonalPairedPlaneRotation_zero e f d))).HasEigenvalue z → ‖z‖ ≤ 2 := by
  let a := planeWeight (e (.inl 0)) (e (.inl 1))
  let b := planeWeight (f (.inl 0)) (f (.inl 1))
  obtain ⟨u, hu⟩ := scaled_planeRotation_coordinate_weights e
  obtain ⟨v, hv⟩ := scaled_planeRotation_coordinate_weights f
  have hu₁ (t : ℝ) (i : P) :
      (complexCoordinateAction P (typeACompactPlaneRotation e t)).toLin' (u i) =
        Complex.exp ((a i : ℂ) * Complex.I * (t : ℂ)) • u i := by simpa [a] using hu 1 t i
  obtain ⟨l, rfl, hl⟩ : ∃ l : ℤ, d = (l : ℝ) ∧ (l = 1 ∨ l = -1) := by
    rcases hd with rfl | rfl
    · exact ⟨1, by norm_num, Or.inl rfl⟩
    · exact ⟨-1, by norm_num, Or.inr rfl⟩
  let m (X : powersetCard P j × powersetCard Q k) : ℤ :=
    (∑ i, a (powersetCard.ofFinEmbEquiv.symm X.1 i)) +
      ∑ i, l * b (powersetCard.ofFinEmbEquiv.symm X.2 i)
  apply rotationSpectralNormBound_of_exponential_basis _ _ _ _
    (contMDiff_orthogonalPairedPlaneRotation e f l) _
    (Basis.tensorProduct (u.exteriorPower j) (v.exteriorPower k)) m _ 2
  · intro X
    obtain ⟨h₁, h₂⟩ := exterior_planeWeight_bounds (e (.inl 0)) (e (.inl 1)) X.1
    obtain ⟨h₃, h₄⟩ := exterior_planeWeight_bounds (f (.inl 0)) (f (.inl 1)) X.2
    apply norm_cast_le_two
    all_goals
      dsimp only [m, a, b]
      rw [sum_scaled_planeWeight]
      rcases hl with rfl | rfl <;> omega
  · intro t X
    exact exteriorTensorOfDegrees_eigenbasis_of_diagonal_curves j k u v _ _ a (fun i ↦ l * b i)
      t (hu₁ t) (hv l t) X

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
omit [Fintype V] [DecidableEq V] in
/-- For a short-root rotation, the positive factor has twice its plane weight
and the negative factor is fixed.

Blueprint: unitary_shimura.orthogonal_exterior_tensor_level
-/
theorem orthogonalProductExterior_doubledRotation_bound (j k : ℕ) (e : Fin 2 ⊕ U ≃ P) :
    ∀ z, (imaginaryFiniteRepresentationDifferential (K := K₁₂) (V := W[P,j] ⊗[ℂ] W[Q,k]) inferInstance
      (orthogonalProductExteriorRepresentation (Q := Q) j k)
      (isSmoothFiniteRepresentation_orthogonalProductExterior j k)
      (rootCompactGenerator (I := I₁₂) (orthogonalDoubledPlaneRotation (Q := Q) e)
        (orthogonalDoubledPlaneRotation_zero e))).HasEigenvalue z → ‖z‖ ≤ 2 := by
  let a := planeWeight (e (.inl 0)) (e (.inl 1))
  obtain ⟨u, hu⟩ := scaled_planeRotation_coordinate_weights e
  let v := Pi.basisFun ℂ Q
  let m (X : powersetCard P j × powersetCard Q k) : ℤ :=
    (∑ i, 2 * a (powersetCard.ofFinEmbEquiv.symm X.1 i)) +
      ∑ i : Fin k, (0 : ℤ)
  apply rotationSpectralNormBound_of_exponential_basis _ _ _ _
    (contMDiff_orthogonalDoubledPlaneRotation e) _
    (Basis.tensorProduct (u.exteriorPower j) (v.exteriorPower k)) m _ 2
  · intro X
    obtain ⟨hl, huBound⟩ := exterior_planeWeight_bounds (e (.inl 0)) (e (.inl 1)) X.1
    apply norm_cast_le_two
    all_goals
      dsimp only [m, a]
      rw [sum_scaled_planeWeight, Finset.sum_const_zero, add_zero]
      omega
  · intro t X
    refine exteriorTensorOfDegrees_eigenbasis_of_diagonal_curves j k u v _ _
      (fun i ↦ 2 * a i) (fun _ ↦ 0) t ?_ ?_ X
    · intro i
      simpa [a, orthogonalDoubledPlaneRotation] using hu 2 t i
    · intro i
      change (complexCoordinateAction Q 1).toLin' (v i) = _
      simp

local notation "L₁₂" => GroupLieAlgebra I₁₂ K₁₂

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- If every generator is the tangent of a paired or doubled rotation
up to sign, the exterior tensor has level at most two for the family.

Blueprint: unitary_shimura.orthogonal_exterior_tensor_level
-/
theorem hasRepresentationLevelAtMost_orthogonalProductExterior
    {ι : Type*} (j k : ℕ) (Z : ι → L₁₂)
    (hZ : IsStandardOrthogonalGeneratorFamily (U := U) (V := V) Z) :
    HasRepresentationLevelAtMost (K := K₁₂) (V := W[P,j] ⊗[ℂ] W[Q,k]) (I := I₁₂)
      inferInstance (orthogonalProductExteriorRepresentation j k)
      (isSmoothFiniteRepresentation_orthogonalProductExterior j k) Z 2 := by
  let : AddCommGroup (W[P,j] ⊗[ℂ] W[Q,k]) := Module.addCommMonoidToAddCommGroup ℂ
  let D : L₁₂ → Module.End ℂ (W[P,j] ⊗[ℂ] W[Q,k]) :=
    imaginaryFiniteRepresentationDifferential (I := I₁₂) (K := K₁₂)
      (V := W[P,j] ⊗[ℂ] W[Q,k]) inferInstance
      (orthogonalProductExteriorRepresentation j k)
      (isSmoothFiniteRepresentation_orthogonalProductExterior j k)
  have hneg (x : L₁₂) : D (-x) = -(D x) := by
    simp only [D, imaginaryFiniteRepresentationDifferential_neg]
  refine ⟨by norm_num, fun i z hz ↦ ?_⟩
  change (D (Z i)).HasEigenvalue z at hz
  have transfer (x : L₁₂) (he : Z i = x ∨ Z i = -x)
      (h : ∀ w, (D x).HasEigenvalue w → ‖w‖ ≤ 2) : ‖z‖ ≤ 2 := by
    rcases he with he | he
    · exact h z (he ▸ hz)
    · rw [he, hneg] at hz
      simpa only [norm_neg] using h (-z) (Module.End.hasEigenvalue_neg_iff.mp hz)
  rcases hZ i with ⟨e, f, d, hd, he⟩ | ⟨e, he⟩
  · exact transfer (orthogonalPairedPlaneGenerator e f d) he
      (orthogonalProductExterior_pairedRotation_bound j k e f d hd)
  · exact transfer (orthogonalDoubledPlaneGenerator e) he
      (orthogonalProductExterior_doubledRotation_bound j k e)

end Langlands.RealCoveringGroups
