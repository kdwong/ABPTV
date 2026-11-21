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

local instance (priority := 100) rightConverseComplexEndAlgebra
    (U : Type*) [AddCommGroup U] [Module ℂ U] : Algebra ℝ (Module.End ℂ U) :=
  Algebra.compHom _ Complex.ofRealHom

section SkewCoordinates

variable {J W : Type*} [Fintype J] [DecidableEq J]
  [AddCommGroup W] [Module ℂ W]

local notation "Mat" => Matrix J J ℝ
local notation "so" => LieAlgebra.Orthogonal.so J ℝ

/-- The elementary skew coordinate in the actual matrix orthogonal Lie
algebra, including the zero coordinate when the two indices coincide. -/
def typeBRightSkewCoordinate (i j : J) : so :=
  ⟨Matrix.single i j 1 - Matrix.single j i 1, by
    rw [LieAlgebra.Orthogonal.mem_so]
    simp only [Matrix.transpose_sub, Matrix.transpose_single, neg_sub]⟩

@[simp] theorem typeBRightSkewCoordinate_val (i j : J) :
    (typeBRightSkewCoordinate i j : Mat) = Matrix.single i j 1 - Matrix.single j i 1 := rfl

@[simp] theorem typeBRightSkewCoordinate_self (i : J) :
    typeBRightSkewCoordinate i i = 0 := by
  apply Subtype.ext
  simp [typeBRightSkewCoordinate]

theorem typeBRightSkewCoordinate_reverse (i j : J) :
    typeBRightSkewCoordinate j i = -typeBRightSkewCoordinate i j := by
  apply Subtype.ext
  change Matrix.single j i 1 - Matrix.single i j 1 =
    -(Matrix.single i j 1 - Matrix.single j i 1 : Mat)
  abel

/-- The elementary skew coordinates have the standard four-term bracket. -/
theorem typeBRightSkewCoordinate_bracket (i j k l : J) :
    ⁅typeBRightSkewCoordinate i j, typeBRightSkewCoordinate k l⁆ =
      (if j = k then typeBRightSkewCoordinate i l else 0) -
        (if j = l then typeBRightSkewCoordinate i k else 0) -
        (if i = k then typeBRightSkewCoordinate j l else 0) +
        (if i = l then typeBRightSkewCoordinate j k else 0) := by
  by_cases hjk : j = k <;> by_cases hjl : j = l <;>
    by_cases hik : i = k <;> by_cases hil : i = l
  all_goals
    apply Subtype.ext
    simp_all [typeBRightSkewCoordinate, Ring.lie_def, mul_sub, sub_mul,
      mul_add, add_mul, mul_neg, neg_mul, eq_comm] <;> abel

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- Every real skew matrix is the half-sum of its entries times the
elementary skew coordinates. -/
theorem typeBRightSkewCoordinate_expansion (X : so) :
    X = (1 / 2 : ℝ) • ∑ i : J, ∑ j : J, (X : Mat) i j • typeBRightSkewCoordinate i j := by
  let inc := (LieAlgebra.Orthogonal.so J ℝ).incl
  apply Subtype.ext
  change (X : Mat) = inc ((1 / 2 : ℝ) •
    ∑ i : J, ∑ j : J, (X : Mat) i j • typeBRightSkewCoordinate i j)
  rw [map_smul, map_sum]
  simp_rw [map_sum, map_smul]
  change (X : Mat) = (1 / 2 : ℝ) • ∑ i : J, ∑ j : J,
    (X : Mat) i j • (Matrix.single i j 1 - Matrix.single j i 1 : Mat)
  ext i j
  have hskew : (X : Mat) j i = -(X : Mat) i j :=
    congrArg (fun A : Mat ↦ A i j)
      ((LieAlgebra.Orthogonal.mem_so J ℝ (X : Mat)).mp X.property)
  simp only [smul_sub, Finset.sum_sub_distrib, Matrix.smul_apply,
    Matrix.sub_apply, Matrix.sum_apply]
  have hforward : (∑ k : J, ∑ l : J, (X : Mat) k l • Matrix.single k l 1 : Mat) i j =
      (X : Mat) i j := by
    simp [Matrix.sum_apply, Matrix.smul_apply, Matrix.single, smul_eq_mul, ite_and, eq_comm]
  have hreverse : (∑ k : J, ∑ l : J, (X : Mat) k l • Matrix.single l k 1 : Mat) i j =
      (X : Mat) j i := by
    simp [Matrix.sum_apply, Matrix.smul_apply, Matrix.single, smul_eq_mul, ite_and, eq_comm]
  have hf := hforward
  have hr := hreverse
  simp only [Matrix.sum_apply, Matrix.smul_apply] at hf hr
  rw [hf, hr, hskew]
  norm_num [smul_eq_mul]
  ring

/-- The actual orthogonal Lie algebra is spanned by its elementary skew
coordinates; the index set includes both orders of each pair. -/
theorem typeBRightSkewCoordinate_span :
    Submodule.span ℝ (Set.range (fun p : J × J ↦ typeBRightSkewCoordinate p.1 p.2)) = ⊤ := by
  apply top_unique
  intro X _
  rw [typeBRightSkewCoordinate_expansion X]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)

/-- The real-linear extension of an ordered skew-coordinate prescription. -/
def typeBRightSkewCoordinateLinearMap (T : J → J → Module.End ℂ W) :
    so →ₗ[ℝ] Module.End ℂ W where
  toFun X := (1 / 2 : ℝ) • ∑ i : J, ∑ j : J, (X : Mat) i j • T i j
  map_add' X Y := by
    change (1 / 2 : ℝ) • ∑ i : J, ∑ j : J,
      ((X : Mat) i j + (Y : Mat) i j) • T i j = _
    simp only [add_smul, Finset.sum_add_distrib, smul_add]
  map_smul' r X := by
    change (1 / 2 : ℝ) • ∑ i : J, ∑ j : J, (r * (X : Mat) i j) • T i j = _
    simp_rw [mul_smul, ← Finset.smul_sum]
    exact smul_comm (1 / 2 : ℝ) r _

theorem typeBRightSkewCoordinateLinearMap_coordinate
    (T : J → J → Module.End ℂ W) (hneg : ∀ i j, T j i = -T i j) (i j : J) :
    typeBRightSkewCoordinateLinearMap T (typeBRightSkewCoordinate i j) = T i j := by
  change (1 / 2 : ℝ) • ∑ k : J, ∑ l : J,
    ((Matrix.single i j 1 - Matrix.single j i 1 : Mat) k l) • T k l = T i j
  simp only [Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib]
  have hsingle (a b : J) :
      (∑ k : J, ∑ l : J, (Matrix.single a b 1 : Mat) k l • T k l) = T a b := by
    simp [Matrix.single, ite_smul, ite_and, eq_comm]
  rw [hsingle, hsingle, hneg]
  module

set_option maxHeartbeats 2500000 in
/-- An antisymmetric operator family satisfying the four-term skew-matrix
bracket extends uniquely to a real Lie algebra homomorphism on the actual
matrix orthogonal Lie algebra. -/
theorem existsUnique_typeBRightSkewCoordinate_lieHom
    (T : J → J → Module.End ℂ W) (hneg : ∀ i j, T j i = -T i j)
    (hbracket : ∀ i j k l, ⁅T i j, T k l⁆ =
      (if j = k then T i l else 0) - (if j = l then T i k else 0) -
        (if i = k then T j l else 0) + (if i = l then T j k else 0)) :
    ∃! D : so →ₗ⁅ℝ⁆ Module.End ℂ W,
      ∀ i j, D (typeBRightSkewCoordinate i j) = T i j := by
  let D := typeBRightSkewCoordinateLinearMap T
  have hD (i j : J) : D (typeBRightSkewCoordinate i j) = T i j :=
    typeBRightSkewCoordinateLinearMap_coordinate T hneg i j
  let lhs := (LieModule.toEnd ℝ so so).toLinearMap.compr₂ D
  let rhs := (LieModule.toEnd ℝ (Module.End ℂ W) (Module.End ℂ W)).toLinearMap.compl₁₂ D D
  have hEq : lhs = rhs := by
    have hite (p : Prop) [Decidable p] (X : so) :
        D (if p then X else 0) = if p then D X else 0 := by
      by_cases h : p <;> simp only [h, if_true, if_false, map_zero]
    apply LinearMap.ext_on_range typeBRightSkewCoordinate_span
    rintro ⟨i, j⟩
    apply LinearMap.ext_on_range typeBRightSkewCoordinate_span
    rintro ⟨k, l⟩
    change D ⁅typeBRightSkewCoordinate i j, typeBRightSkewCoordinate k l⁆ =
      ⁅D (typeBRightSkewCoordinate i j), D (typeBRightSkewCoordinate k l)⁆
    rw [typeBRightSkewCoordinate_bracket]
    simp only [map_add, map_sub, hite, hD]
    exact (hbracket i j k l).symm
  let L : so →ₗ⁅ℝ⁆ Module.End ℂ W :=
    { D with map_lie' := by intro X Y; exact LinearMap.congr_fun₂ hEq X Y }
  refine ⟨L, hD, fun L' hL' ↦ ?_⟩
  have hlinear : L'.toLinearMap = L.toLinearMap := by
    apply LinearMap.ext_on_range typeBRightSkewCoordinate_span
    rintro ⟨i, j⟩
    exact (hL' i j).trans (hD i j).symm
  exact DFunLike.ext _ _ (fun X ↦ LinearMap.congr_fun hlinear X)

/-- The real-linear skew-matrix sandwich $X\mapsto PXP^t$. For an
orthogonal matrix this is its actual adjoint action. -/
def typeBRightSkewSandwich (P : Mat) : so →ₗ[ℝ] so where
  toFun X := ⟨P * (X : Mat) * Pᵀ, by
    rw [LieAlgebra.Orthogonal.mem_so]
    have hX := (LieAlgebra.Orthogonal.mem_so J ℝ (X : Mat)).mp X.property
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hX,
      mul_neg, neg_mul, mul_assoc]⟩
  map_add' X Y := by
    apply Subtype.ext
    change P * ((X : Mat) + (Y : Mat)) * Pᵀ = _
    simp only [mul_add, add_mul]
    rfl
  map_smul' r X := by
    apply Subtype.ext
    change P * (r • (X : Mat)) * Pᵀ = r • (P * (X : Mat) * Pᵀ)
    rw [Matrix.mul_smul, Matrix.smul_mul]

/-- On an actual special orthogonal element, the skew sandwich is precisely
matrix conjugation by that element and its actual group inverse. -/
theorem typeBRightSkewSandwich_orthogonal_val
    (P : Matrix.specialOrthogonalGroup J ℝ) (X : so) :
    (typeBRightSkewSandwich P.val X : Mat) = P.val * (X : Mat) * (P⁻¹).val := by
  have hPP : P.val * P.valᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp P.property).1
  have hpi : P.val * (P⁻¹).val = 1 :=
    congrArg (fun g : Matrix.specialOrthogonalGroup J ℝ ↦ g.val) (mul_inv_cancel P)
  have hinv : (P⁻¹).val = P.valᵀ :=
    (Matrix.inv_eq_right_inv hpi).symm.trans (Matrix.inv_eq_right_inv hPP)
  rw [hinv]
  rfl

private theorem rightConverse_signedColumns_single_sandwich
    (P : Mat) (π : Equiv.Perm J) (d : J → ℤˣ)
    (hP : ∀ i j, P i j = if i = π j then ((d j : ℤ) : ℝ) else 0) (i j : J) :
    P * Matrix.single i j 1 * Pᵀ =
      Matrix.single (π i) (π j) (((d i : ℤ) : ℝ) * ((d j : ℤ) : ℝ)) := by
  have h (a b : J) : (P * Matrix.single i j 1 * Pᵀ : Mat) a b = P a i * P b j := by
    have hcol (s : J) : (P * Matrix.single i j 1 : Mat) a s =
        if s = j then P a i else 0 := by
      by_cases hs : s = j
      · subst s
        simp
      · simp [Matrix.mul_single_apply_of_ne _ i j a _ hs P, hs]
    rw [Matrix.mul_apply]
    simp only [hcol, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, Matrix.transpose_apply]
  ext a b
  rw [h, hP a i, hP b j]
  by_cases ha : a = π i <;> by_cases hb : b = π j <;>
    simp [Matrix.single, ha, hb, eq_comm]

/-- Signed-column conjugation on each elementary skew coordinate has
the product of the two column signs. -/
theorem typeBRightSkewSandwich_coordinate
    (P : Mat) (π : Equiv.Perm J) (d : J → ℤˣ)
    (hP : ∀ i j, P i j = if i = π j then ((d j : ℤ) : ℝ) else 0) (i j : J) :
    typeBRightSkewSandwich P (typeBRightSkewCoordinate i j) =
      (((d i : ℤ) : ℝ) * ((d j : ℤ) : ℝ)) • typeBRightSkewCoordinate (π i) (π j) := by
  apply Subtype.ext
  change P * (Matrix.single i j 1 - Matrix.single j i 1) * Pᵀ =
    (((d i : ℤ) : ℝ) * ((d j : ℤ) : ℝ)) •
      (Matrix.single (π i) (π j) 1 - Matrix.single (π j) (π i) 1 : Mat)
  rw [mul_sub, sub_mul, rightConverse_signedColumns_single_sandwich P π d hP i j,
    rightConverse_signedColumns_single_sandwich P π d hP j i,
    mul_comm ((d j : ℤ) : ℝ) ((d i : ℤ) : ℝ)]
  simp only [smul_sub, Matrix.smul_single, smul_eq_mul, mul_one]

/-- Intertwining the prescribed coordinate operators implies intertwining
the complete orthogonal Lie action under the actual signed matrix action. -/
theorem typeBRightSkew_lieHom_equivariant_of_coordinates
    (L : so →ₗ⁅ℝ⁆ Module.End ℂ W) (u : Module.End ℂ W)
    (P : Mat) (π : Equiv.Perm J) (d : J → ℤˣ)
    (hP : ∀ i j, P i j = if i = π j then ((d j : ℤ) : ℝ) else 0)
    (hcoord : ∀ i j, u * L (typeBRightSkewCoordinate i j) =
      (((d i : ℤ) : ℝ) * ((d j : ℤ) : ℝ)) •
        (L (typeBRightSkewCoordinate (π i) (π j)) * u)) :
    ∀ X : so, u * L X = L (typeBRightSkewSandwich P X) * u := by
  let lhs : so →ₗ[ℝ] Module.End ℂ W :=
    { toFun X := u * L X
      map_add' X Y := by rw [map_add, mul_add]
      map_smul' r X := by
        change u * L (r • X) = r • (u * L X)
        rw [map_smul, Algebra.mul_smul_comm] }
  let rhs : so →ₗ[ℝ] Module.End ℂ W :=
    { toFun X := L (typeBRightSkewSandwich P X) * u
      map_add' X Y := by rw [map_add, map_add, add_mul]
      map_smul' r X := by
        change L (typeBRightSkewSandwich P (r • X)) * u =
          r • (L (typeBRightSkewSandwich P X) * u)
        rw [map_smul, map_smul, Algebra.smul_mul_assoc] }
  have hmaps : lhs = rhs := by
    apply LinearMap.ext_on_range typeBRightSkewCoordinate_span
    rintro ⟨i, j⟩
    change u * L (typeBRightSkewCoordinate i j) =
      L (typeBRightSkewSandwich P (typeBRightSkewCoordinate i j)) * u
    rw [typeBRightSkewSandwich_coordinate P π d hP, map_smul, Algebra.smul_mul_assoc]
    exact hcoord i j
  exact fun X ↦ LinearMap.congr_fun hmaps X

end SkewCoordinates

section EvenCliffordCoordinates

variable {J F : Type*} [Fintype J] [DecidableEq J]
  [AddCommGroup F] [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F]

local instance rightConverseCoordinateOrder : LinearOrder J :=
  LinearOrder.lift' (Fintype.equivFin J) (Fintype.equivFin J).injective

local notation "Q₋" => QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ))
local notation "Cl" => CliffordAlgebra Q₋
local notation "Cl₀" => CliffordAlgebra.even Q₋
local notation "v" => fun i : J ↦ CliffordAlgebra.ι Q₋ (Pi.basisFun ℝ J i)

/-- The oriented negative coordinate bivector in the actual even Clifford
algebra, with its diagonal terms set to zero. -/
def typeBRightEvenCliffordBivector (i j : J) : Cl₀ :=
  if i = j then 0 else
    -⟨v i * v j, CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero Q₋ _ _⟩

@[simp] theorem typeBRightEvenCliffordBivector_self (i : J) :
    typeBRightEvenCliffordBivector i i = 0 := by
  simp [typeBRightEvenCliffordBivector]

theorem typeBRightEvenCliffordBivector_val {i j : J} (hij : i ≠ j) :
    (typeBRightEvenCliffordBivector i j : Cl) = -(v i * v j) := by
  simp [typeBRightEvenCliffordBivector, hij]

theorem typeBRightEvenCliffordBivector_reverse (i j : J) :
    typeBRightEvenCliffordBivector j i = -typeBRightEvenCliffordBivector i j := by
  by_cases hij : i = j
  · subst j
    simp
  · apply Subtype.ext
    rw [typeBRightEvenCliffordBivector_val (Ne.symm hij)]
    change -(v j * v i) = -(typeBRightEvenCliffordBivector i j : Cl)
    rw [typeBRightEvenCliffordBivector_val hij]
    exact congrArg (fun x : Cl ↦ -x)
      (CliffordAlgebra.ι_mul_ι_comm_of_isOrtho
        (typeDCliffordCoordinate_ortho (-1) j i (Ne.symm hij)))

private theorem rightCoordinateVector_sq (i : J) : v i * v i = -1 := by
  rw [CliffordAlgebra.ι_sq_scalar, typeDCliffordCoordinate_sq]
  simp

theorem typeBRightEvenCliffordBivector_sq {i j : J} (hij : i ≠ j) :
    typeBRightEvenCliffordBivector i j * typeBRightEvenCliffordBivector i j = -1 := by
  have hcomm : v j * v i = -(v i * v j) :=
    CliffordAlgebra.ι_mul_ι_comm_of_isOrtho
      (typeDCliffordCoordinate_ortho (-1) j i (Ne.symm hij))
  apply Subtype.ext
  change (typeBRightEvenCliffordBivector i j : Cl) *
    (typeBRightEvenCliffordBivector i j : Cl) = -1
  rw [typeBRightEvenCliffordBivector_val hij, neg_mul_neg]
  calc
    (v i * v j) * (v i * v j) = v i * (v j * v i) * v j := by noncomm_ring
    _ = -((v i * v i) * (v j * v j)) := by rw [hcomm]; noncomm_ring
    _ = -1 := by rw [rightCoordinateVector_sq, rightCoordinateVector_sq]; noncomm_ring

theorem typeBRightEvenCliffordBivector_mul_middle
    {i j k : J} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    typeBRightEvenCliffordBivector i j * typeBRightEvenCliffordBivector j k =
      typeBRightEvenCliffordBivector i k := by
  apply Subtype.ext
  change (typeBRightEvenCliffordBivector i j : Cl) *
    (typeBRightEvenCliffordBivector j k : Cl) = (typeBRightEvenCliffordBivector i k : Cl)
  rw [typeBRightEvenCliffordBivector_val hij,
    typeBRightEvenCliffordBivector_val hjk,
    typeBRightEvenCliffordBivector_val hik, neg_mul_neg]
  calc
    (v i * v j) * (v j * v k) = v i * (v j * v j) * v k := by noncomm_ring
    _ = -(v i * v k) := by rw [rightCoordinateVector_sq]; noncomm_ring

theorem typeBRightEvenCliffordBivector_commute_disjoint
    {i j k l : J} (hij : i ≠ j) (hkl : k ≠ l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    Commute (typeBRightEvenCliffordBivector i j) (typeBRightEvenCliffordBivector k l) := by
  have h₁ : v j * v k = -(v k * v j) :=
    CliffordAlgebra.ι_mul_ι_comm_of_isOrtho (typeDCliffordCoordinate_ortho (-1) j k hjk)
  have h₂ : v i * v k = -(v k * v i) :=
    CliffordAlgebra.ι_mul_ι_comm_of_isOrtho (typeDCliffordCoordinate_ortho (-1) i k hik)
  have h₃ : v j * v l = -(v l * v j) :=
    CliffordAlgebra.ι_mul_ι_comm_of_isOrtho (typeDCliffordCoordinate_ortho (-1) j l hjl)
  have h₄ : v i * v l = -(v l * v i) :=
    CliffordAlgebra.ι_mul_ι_comm_of_isOrtho (typeDCliffordCoordinate_ortho (-1) i l hil)
  show typeBRightEvenCliffordBivector i j * typeBRightEvenCliffordBivector k l =
    typeBRightEvenCliffordBivector k l * typeBRightEvenCliffordBivector i j
  apply Subtype.ext
  change (typeBRightEvenCliffordBivector i j : Cl) *
      (typeBRightEvenCliffordBivector k l : Cl) =
    (typeBRightEvenCliffordBivector k l : Cl) * (typeBRightEvenCliffordBivector i j : Cl)
  rw [typeBRightEvenCliffordBivector_val hij, typeBRightEvenCliffordBivector_val hkl]
  simp only [neg_mul_neg]
  calc
    (v i * v j) * (v k * v l) = v i * (v j * v k) * v l := by noncomm_ring
    _ = -(v i * (v k * v j) * v l) := by rw [h₁]; noncomm_ring
    _ = (v k * v i) * v j * v l := by
      simp only [← mul_assoc]
      rw [h₂]
      noncomm_ring
    _ = v k * (v i * (v j * v l)) := by noncomm_ring
    _ = -(v k * (v i * (v l * v j))) := by rw [h₃]; noncomm_ring
    _ = v k * (v l * v i) * v j := by
      calc
        _ = -(v k * ((v i * v l) * v j)) := by noncomm_ring
        _ = _ := by rw [h₄]; noncomm_ring
    _ = (v k * v l) * (v i * v j) := by noncomm_ring

theorem typeBRightEvenCliffordBivector_mul_middle_reverse
    {i j k : J} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    typeBRightEvenCliffordBivector j k * typeBRightEvenCliffordBivector i j =
      -typeBRightEvenCliffordBivector i k := by
  have h := typeBRightEvenCliffordBivector_mul_middle (Ne.symm hjk) (Ne.symm hik) (Ne.symm hij)
  rw [typeBRightEvenCliffordBivector_reverse j k,
    typeBRightEvenCliffordBivector_reverse i j,
    typeBRightEvenCliffordBivector_reverse i k] at h
  simpa only [neg_mul_neg] using h

/-- Clifford conjugation on signed coordinate vectors gives exactly the
product of the two signs on the oriented even bivector. This is written
as an intertwining identity, without choosing a representative for the
central sign of the Spin element. -/
theorem typeBRightEvenCliffordBivector_intertwines_signedCoordinates
    (g : spinGroup Q₋) (π : Equiv.Perm J) (d : J → ℤˣ)
    (hcoord : ∀ i, (spinVectorAction Q₋ g : Module.End ℝ (J → ℝ)) (Pi.basisFun ℝ J i) =
      ((d i : ℤ) : ℝ) • Pi.basisFun ℝ J (π i)) (i j : J) :
    evenCliffordSpinInclusion g * typeBRightEvenCliffordBivector i j =
      (((d i : ℤ) : ℝ) * ((d j : ℤ) : ℝ)) •
        (typeBRightEvenCliffordBivector (π i) (π j) * evenCliffordSpinInclusion g) := by
  by_cases hij : i = j
  · subst j
    simp
  have hπ : π i ≠ π j := π.injective.ne hij
  have hgi : ((g⁻¹ : spinGroup Q₋) : Cl) * (g : Cl) = 1 :=
    congrArg Subtype.val (inv_mul_cancel g)
  have hvector (k : J) : (g : Cl) * v k =
      ((d k : ℤ) : ℝ) • (v (π k) * (g : Cl)) := by
    calc
      _ = ((g : Cl) * v k * (g⁻¹ : spinGroup Q₋)) * (g : Cl) := by
        rw [mul_assoc, hgi, mul_one]
      _ = _ := by
        rw [← ι_spinVectorAction Q₋ g (Pi.basisFun ℝ J k), hcoord k,
          map_smul, smul_mul_assoc]
  apply Subtype.ext
  change (g : Cl) * (typeBRightEvenCliffordBivector i j : Cl) =
    (((d i : ℤ) : ℝ) * ((d j : ℤ) : ℝ)) •
      ((typeBRightEvenCliffordBivector (π i) (π j) : Cl) * (g : Cl))
  rw [typeBRightEvenCliffordBivector_val hij, typeBRightEvenCliffordBivector_val hπ]
  calc
    (g : Cl) * -(v i * v j) = -(((g : Cl) * v i) * v j) := by noncomm_ring
    _ = -((((d i : ℤ) : ℝ) • (v (π i) * (g : Cl))) * v j) := by rw [hvector i]
    _ = -(((d i : ℤ) : ℝ) • (v (π i) * ((g : Cl) * v j))) := by
      rw [smul_mul_assoc, mul_assoc]
    _ = -(((d i : ℤ) : ℝ) •
        (v (π i) * (((d j : ℤ) : ℝ) • (v (π j) * (g : Cl))))) := by rw [hvector j]
    _ = _ := by
      simp only [mul_smul_comm, smul_smul, smul_neg, neg_mul, mul_assoc]

end EvenCliffordCoordinates

section TensorBracketAlgebra

private theorem rightConverse_bracket_of_anticommuting_factors
    {B : Type*} [Ring B] (a b u v : B)
    (hab : a * b = -(b * a)) (hav : Commute a v) (hbu : Commute b u) :
    ⁅a * u, b * v⁆ = a * b * (u * v + v * u) := by
  rw [Ring.lie_def, show a * u * (b * v) = a * b * (u * v) by
    rw [← mul_assoc (a * u), mul_assoc a, hbu.eq.symm, ← mul_assoc a, mul_assoc],
    show b * v * (a * u) = -(a * b * (v * u)) by
      rw [← mul_assoc (b * v), mul_assoc b, hav.eq.symm, ← mul_assoc b,
        show b * a = -(a * b) by rw [hab, neg_neg], neg_mul, neg_mul, mul_assoc]]
  rw [sub_neg_eq_add, mul_add]

private theorem rightConverse_scaled_middle_bracket
    {B : Type*} [Ring B] (a b c s t u : B)
    (hab : a * b = c) (hba : b * a = -c)
    (hat : Commute a t) (hbs : Commute b s)
    (hp : 1 - s - t + s * t + t * s - u = 0) :
    ⁅a * (2 * s - 1), b * (2 * t - 1)⁆ = 2 * c * (2 * u - 1) := by
  have hanti : a * b = -(b * a) := by rw [hab, hba, neg_neg]
  have hav : Commute a (2 * t - 1) :=
    ((Commute.ofNat_right a 2).mul_right hat).sub_right (Commute.one_right a)
  have hbu : Commute b (2 * s - 1) :=
    ((Commute.ofNat_right b 2).mul_right hbs).sub_right (Commute.one_right b)
  rw [rightConverse_bracket_of_anticommuting_factors a b _ _ hanti hav hbu, hab]
  have hpol : (2 * s - 1) * (2 * t - 1) + (2 * t - 1) * (2 * s - 1) =
      2 * (2 * u - 1) := by
    calc
      _ = 4 * (1 - s - t + s * t + t * s - u) + 2 * (2 * u - 1) := by noncomm_ring
      _ = _ := by rw [hp]; simp
  rw [hpol]
  noncomm_ring

/-- The three-coordinate alternating sum converts the two anticommuting
Clifford factors into the first-order compact bracket relation. -/
theorem typeBRightTensor_middle_bracket_of_alternating_sum
    {B : Type*} [Ring B] [Algebra ℂ B] (a b c s t u : B)
    (hab : a * b = c) (hba : b * a = -c)
    (hat : Commute a t) (hbs : Commute b s)
    (hp : 1 - s - t + s * t + t * s - u = 0) :
    ⁅a * (s - (1 / 2 : ℂ) • 1), b * (t - (1 / 2 : ℂ) • 1)⁆ =
      c * (u - (1 / 2 : ℂ) • 1) := by
  have hscale (x y : B) : x * (y - (1 / 2 : ℂ) • 1) =
      (1 / 2 : ℂ) • (x * (2 * y - 1)) := by
    rw [← Algebra.mul_smul_comm, smul_sub, two_mul, ← two_smul ℂ y, smul_smul,
      show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]
  have hscaled := rightConverse_scaled_middle_bracket a b c s t u hab hba hat hbs hp
  have htwo : (2 : B) * c * (2 * u - 1) = (2 : ℂ) • (c * (2 * u - 1)) := by
    rw [Algebra.smul_def, map_ofNat, mul_assoc]
  calc
    _ = ((1 / 2 : ℂ) * (1 / 2)) • ⁅a * (2 * s - 1), b * (2 * t - 1)⁆ := by
      rw [hscale, hscale, smul_lie, lie_smul, smul_smul]
    _ = ((1 / 2 : ℂ) * (1 / 2)) • ((2 : ℂ) • (c * (2 * u - 1))) := by
      rw [hscaled, htwo]
    _ = (1 / 2 : ℂ) • (c * (2 * u - 1)) := by
      rw [smul_smul]
      norm_num
    _ = c * (u - (1 / 2 : ℂ) • 1) := (hscale c u).symm

/-- Antisymmetry, the shared-middle bracket, and disjoint commutation
imply the complete skew-coordinate bracket formula. -/
theorem typeBRightCoordinate_bracket_of_middle_and_disjoint
    {J B : Type*} [DecidableEq J] [LieRing B]
    (T : J → J → B) (hzero : ∀ i, T i i = 0) (hneg : ∀ i j, T j i = -T i j)
    (hmiddle : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ⁅T i j, T j k⁆ = T i k)
    (hdisjoint : ∀ i j k l, i ≠ j → k ≠ l → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
      ⁅T i j, T k l⁆ = 0) :
    ∀ i j k l, ⁅T i j, T k l⁆ =
      (if j = k then T i l else 0) - (if j = l then T i k else 0) -
        (if i = k then T j l else 0) + (if i = l then T j k else 0) := by
  intro i j k l
  by_cases hij : i = j
  · subst j
    simp only [hzero, zero_lie]
    abel
  by_cases hkl : k = l
  · subst l
    simp only [hzero, lie_zero]
    abel
  by_cases hjk : j = k
  · subst k
    by_cases hil : i = l
    · subst l
      rw [hneg i j]
      simp [hij, (Ne.symm hij), hzero]
    · simpa [if_pos rfl, if_neg hij, if_neg (Ne.symm hij),
        if_neg hil, if_neg hkl, sub_zero, add_zero] using hmiddle i j l hij hil hkl
  by_cases hil : i = l
  · subst l
    have hbr : ⁅T i j, T k i⁆ = T j k := by
      calc
        _ = -⁅T k i, T i j⁆ := (lie_skew _ _).symm
        _ = -T k j := congrArg (fun x : B ↦ -x)
          (hmiddle k i j hkl (Ne.symm hjk) hij)
        _ = T j k := by rw [hneg j k, neg_neg]
    simpa [if_neg hjk, if_neg (Ne.symm hij), if_neg (Ne.symm hkl),
      if_pos rfl, zero_sub, sub_zero, zero_add] using hbr
  by_cases hik : i = k
  · subst k
    by_cases hjl : j = l
    · subst l
      simp [hij, (Ne.symm hij), hzero]
    · have hbr : ⁅T i j, T i l⁆ = -T j l := by
        have h := hmiddle j i l (Ne.symm hij) hjl hil
        rw [hneg i j, neg_lie] at h
        exact neg_injective (by simpa [neg_neg] using h)
      simpa [if_neg hjk, if_neg hjl, if_pos rfl, if_neg hil,
        zero_sub, sub_zero, zero_sub, add_zero] using hbr
  by_cases hjl : j = l
  · subst l
    have hbr : ⁅T i j, T k j⁆ = -T i k := by
      have h := hmiddle i j k hij hik hjk
      rw [hneg j k, lie_neg]
      exact congrArg (fun x : B ↦ -x) h
    simpa [if_neg hjk, if_pos rfl, if_neg hik, if_neg hij,
      zero_sub, sub_zero, add_zero] using hbr
  simpa [if_neg hjk, if_neg hjl, if_neg hik, if_neg hil,
    sub_zero, add_zero] using hdisjoint i j k l hij hkl hik hil hjk hjl

end TensorBracketAlgebra

section TwoRowTensorCoordinates

variable {J V F : Type*} [Fintype J] [DecidableEq J]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup F] [Module ℂ F]
  [Module ℝ F] [IsScalarTower ℝ ℂ F]

local notation "Q₋" => QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ))
local notation "Cl₀" => CliffordAlgebra.even Q₋
local notation "W" => V ⊗[ℂ] F

theorem rightConverse_tensor_commute
    (a : Module.End ℂ F) (s : Module.End ℂ V) :
    Commute (a.lTensor V) (s.rTensor F) := by
  show a.lTensor V * s.rTensor F = s.rTensor F * a.lTensor V
  apply TensorProduct.ext'
  intro v f
  simp only [Module.End.mul_apply, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]

private theorem rightConverse_three_swap_conj
    {i j k : J} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Equiv.swap i j * Equiv.swap j k * Equiv.swap i j = Equiv.swap i k := by
  ext x
  by_cases hxi : x = i <;> by_cases hxj : x = j <;> by_cases hxk : x = k <;>
    simp_all [Equiv.Perm.mul_apply, Equiv.swap_apply_def, eq_comm]

/-- Three-coordinate sign exclusion gives the six-term alternating sum
for two transpositions with a common middle coordinate. -/
theorem typeBRightTensor_three_coordinate_alternating_sum
    (σ : Representation ℂ (Equiv.Perm J) V) (hσ : ExcludesTripleSign σ)
    {i j k : J} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    1 - σ (Equiv.swap i j) - σ (Equiv.swap j k) +
        σ (Equiv.swap i j) * σ (Equiv.swap j k) +
        σ (Equiv.swap j k) * σ (Equiv.swap i j) - σ (Equiv.swap i k) = 0 := by
  let s := σ (Equiv.swap i j)
  let t := σ (Equiv.swap j k)
  have hs : s * s = 1 := by
    change σ (Equiv.swap i j) * σ (Equiv.swap i j) = 1
    rw [← map_mul, Equiv.swap_mul_self, map_one]
  have ht : t * t = 1 := by
    change σ (Equiv.swap j k) * σ (Equiv.swap j k) = 1
    rw [← map_mul, Equiv.swap_mul_self, map_one]
  have hstu : s * t * s = σ (Equiv.swap i k) := by
    simpa only [s, t, map_mul] using
      congrArg σ (rightConverse_three_swap_conj hij hik hjk)
  have htst : t * s * t = σ (Equiv.swap i k) := by
    have h := congrArg σ (rightConverse_three_swap_conj (Ne.symm hjk) (Ne.symm hik) (Ne.symm hij))
    simpa only [s, t, Equiv.swap_comm k j, Equiv.swap_comm j i,
      Equiv.swap_comm k i, map_mul] using h
  have hbraid : s * t * s = t * s * t := hstu.trans htst.symm
  have hp : 1 - s - t + s * t + t * s - s * t * s = 0 := by
    apply (rankTwo_alternating_sum_eq_zero_iff s t hs ht hbraid).mpr
    intro v hv hw
    have hv' : σ (Equiv.swap j i) v = -v := by
      simpa only [s, Equiv.swap_comm j i] using hv
    exact hσ (Ne.symm hij) hjk hik hv' hw
  simpa only [s, t, hstu] using hp

/-- The converse plane operator on the actual tensor of a permutation
representation and an even Clifford inducing action. -/
def typeBRightConverseTensorCoordinate
    (Φ : Cl₀ →ₐ[ℝ] Module.End ℂ F)
    (σ : Representation ℂ (Equiv.Perm J) V) (i j : J) : Module.End ℂ W :=
  (Φ (typeBRightEvenCliffordBivector i j)).lTensor V *
    ((σ (Equiv.swap i j)).rTensor F - (1 / 2 : ℂ) • 1)

@[simp] theorem typeBRightConverseTensorCoordinate_self
    (Φ : Cl₀ →ₐ[ℝ] Module.End ℂ F)
    (σ : Representation ℂ (Equiv.Perm J) V) (i : J) :
    typeBRightConverseTensorCoordinate Φ σ i i = 0 := by
  simp [typeBRightConverseTensorCoordinate]

theorem typeBRightConverseTensorCoordinate_reverse
    (Φ : Cl₀ →ₐ[ℝ] Module.End ℂ F)
    (σ : Representation ℂ (Equiv.Perm J) V) (i j : J) :
    typeBRightConverseTensorCoordinate Φ σ j i =
      -typeBRightConverseTensorCoordinate Φ σ i j := by
  dsimp only [typeBRightConverseTensorCoordinate]
  rw [typeBRightEvenCliffordBivector_reverse i j, map_neg, Equiv.swap_comm j i]
  rw [LinearMap.lTensor_neg]
  exact neg_mul ((Φ (typeBRightEvenCliffordBivector i j)).lTensor V)
    ((σ (Equiv.swap i j)).rTensor F - (1 / 2 : ℂ) • 1)

/-- For every permutation representation excluding the three-coordinate
sign, the actual Clifford tensor prescription has the shared-middle
orthogonal Lie bracket. -/
theorem typeBRightConverseTensorCoordinate_bracket_middle
    (Φ : Cl₀ →ₐ[ℝ] Module.End ℂ F)
    (σ : Representation ℂ (Equiv.Perm J) V) (hσ : ExcludesTripleSign σ)
    {i j k : J} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ⁅typeBRightConverseTensorCoordinate Φ σ i j,
      typeBRightConverseTensorCoordinate Φ σ j k⁆ =
        typeBRightConverseTensorCoordinate Φ σ i k := by
  let a := Φ (typeBRightEvenCliffordBivector i j)
  let b := Φ (typeBRightEvenCliffordBivector j k)
  let c := Φ (typeBRightEvenCliffordBivector i k)
  let s := σ (Equiv.swap i j)
  let t := σ (Equiv.swap j k)
  let u := σ (Equiv.swap i k)
  let A := a.lTensor V
  let B := b.lTensor V
  let C := c.lTensor V
  let S := s.rTensor F
  let T := t.rTensor F
  let U := u.rTensor F
  have hab : a * b = c := by
    dsimp only [a, b, c]
    rw [← map_mul, typeBRightEvenCliffordBivector_mul_middle hij hik hjk]
  have hba : b * a = -c := by
    dsimp only [a, b, c]
    rw [← map_mul, typeBRightEvenCliffordBivector_mul_middle_reverse hij hik hjk, map_neg]
  have hAB : A * B = C := by
    change a.lTensor V * b.lTensor V = c.lTensor V
    rw [← LinearMap.lTensor_mul, hab]
  have hBA : B * A = -C := by
    change b.lTensor V * a.lTensor V = -c.lTensor V
    rw [← LinearMap.lTensor_mul, hba, LinearMap.lTensor_neg]
  have hp : 1 - s - t + s * t + t * s - u = 0 :=
    typeBRightTensor_three_coordinate_alternating_sum σ hσ hij hik hjk
  have hR1 : (1 : Module.End ℂ V).rTensor F = 1 := LinearMap.rTensor_id F V
  have hsub (x y : Module.End ℂ V) :
      (x - y).rTensor F = x.rTensor F - y.rTensor F :=
    (LinearMap.rTensorHom F).map_sub x y
  have hp' : 1 - S - T + S * T + T * S - U = 0 := by
    simpa only [hsub, LinearMap.rTensor_add, LinearMap.rTensor_mul,
      LinearMap.rTensor_zero, hR1, S, T, U] using congrArg (LinearMap.rTensor F) hp
  change ⁅A * (S - (1 / 2 : ℂ) • 1), B * (T - (1 / 2 : ℂ) • 1)⁆ =
    C * (U - (1 / 2 : ℂ) • 1)
  exact typeBRightTensor_middle_bracket_of_alternating_sum A B C S T U hAB hBA
    (rightConverse_tensor_commute a t) (rightConverse_tensor_commute b s) hp'

/-- The converse tensor operators commute on disjoint coordinate planes. -/
theorem typeBRightConverseTensorCoordinate_bracket_disjoint
    (Φ : Cl₀ →ₐ[ℝ] Module.End ℂ F)
    (σ : Representation ℂ (Equiv.Perm J) V)
    {i j k l : J} (hij : i ≠ j) (hkl : k ≠ l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    ⁅typeBRightConverseTensorCoordinate Φ σ i j,
      typeBRightConverseTensorCoordinate Φ σ k l⁆ = 0 := by
  let a := Φ (typeBRightEvenCliffordBivector i j)
  let b := Φ (typeBRightEvenCliffordBivector k l)
  let s := σ (Equiv.swap i j)
  let t := σ (Equiv.swap k l)
  let A := a.lTensor V
  let B := b.lTensor V
  let S := s.rTensor F
  let T := t.rTensor F
  let c : Module.End ℂ W := (1 / 2 : ℂ) • 1
  have hab : Commute a b := by
    show a * b = b * a
    dsimp only [a, b]
    rw [← map_mul, ← map_mul,
      (typeBRightEvenCliffordBivector_commute_disjoint hij hkl hik hil hjk hjl).eq]
  have hAB : Commute A B := by
    show a.lTensor V * b.lTensor V = b.lTensor V * a.lTensor V
    rw [← LinearMap.lTensor_mul, ← LinearMap.lTensor_mul, hab.eq]
  have hperm : Equiv.swap i j * Equiv.swap k l = Equiv.swap k l * Equiv.swap i j := by
    ext x
    by_cases hxi : x = i <;> by_cases hxj : x = j <;>
      by_cases hxk : x = k <;> by_cases hxl : x = l <;>
      simp_all [Equiv.Perm.mul_apply, Equiv.swap_apply_def, eq_comm]
  have hst : Commute s t := by
    show s * t = t * s
    dsimp only [s, t]
    rw [← map_mul, ← map_mul, hperm]
  have hST : Commute S T := by
    show s.rTensor F * t.rTensor F = t.rTensor F * s.rTensor F
    rw [← LinearMap.rTensor_mul, ← LinearMap.rTensor_mul, hst.eq]
  have hcentral (x : Module.End ℂ W) : Commute c x := by
    show c * x = x * c
    dsimp only [c]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one]
  have hAV : Commute A (T - c) :=
    (rightConverse_tensor_commute a t).sub_right (hcentral A).symm
  have hUB : Commute (S - c) B :=
    (rightConverse_tensor_commute b s).symm.sub_left (hcentral B)
  have hUV : Commute (S - c) (T - c) :=
    (hST.sub_left (hcentral T)).sub_right (hcentral (S - c)).symm
  have hprod : Commute (A * (S - c)) (B * (T - c)) :=
    (hAB.mul_right hAV).mul_left (hUB.mul_right hUV)
  change ⁅A * (S - c), B * (T - c)⁆ = 0
  rw [Ring.lie_def, hprod.eq, sub_self]

/-- Three-coordinate sign exclusion supplies every bracket of the actual
Clifford tensor prescription, including repeated and reversed pairs. -/
theorem typeBRightConverseTensorCoordinate_bracket
    (Φ : Cl₀ →ₐ[ℝ] Module.End ℂ F)
    (σ : Representation ℂ (Equiv.Perm J) V) (hσ : ExcludesTripleSign σ) :
    ∀ i j k l, ⁅typeBRightConverseTensorCoordinate Φ σ i j,
        typeBRightConverseTensorCoordinate Φ σ k l⁆ =
      (if j = k then typeBRightConverseTensorCoordinate Φ σ i l else 0) -
        (if j = l then typeBRightConverseTensorCoordinate Φ σ i k else 0) -
        (if i = k then typeBRightConverseTensorCoordinate Φ σ j l else 0) +
        (if i = l then typeBRightConverseTensorCoordinate Φ σ j k else 0) := by
  exact typeBRightCoordinate_bracket_of_middle_and_disjoint
    (typeBRightConverseTensorCoordinate Φ σ)
    (typeBRightConverseTensorCoordinate_self Φ σ)
    (typeBRightConverseTensorCoordinate_reverse Φ σ)
    (fun i j k hij hik hjk ↦
      typeBRightConverseTensorCoordinate_bracket_middle Φ σ hσ hij hik hjk)
    (fun i j k l hij hkl hik hil hjk hjl ↦
      typeBRightConverseTensorCoordinate_bracket_disjoint Φ σ hij hkl hik hil hjk hjl)

set_option backward.isDefEq.respectTransparency false in
/-- The two-row sign condition gives a unique actual matrix orthogonal
Lie action with the prescribed Clifford tensor values on every plane. -/
theorem existsUnique_typeBRightConverseTensor_lieHom
    (Φ : Cl₀ →ₐ[ℝ] Module.End ℂ F)
    (σ : Representation ℂ (Equiv.Perm J) V) (hσ : ExcludesTripleSign σ) :
    ∃! L : LieAlgebra.Orthogonal.so J ℝ →ₗ⁅ℝ⁆ Module.End ℂ W,
      ∀ i j, L (typeBRightSkewCoordinate i j) = typeBRightConverseTensorCoordinate Φ σ i j :=
  existsUnique_typeBRightSkewCoordinate_lieHom (typeBRightConverseTensorCoordinate Φ σ)
    (typeBRightConverseTensorCoordinate_reverse Φ σ)
    (typeBRightConverseTensorCoordinate_bracket Φ σ hσ)

/-- Every specified two-row module, including the trivial module, satisfies
the exact three-coordinate condition used in the converse Lie action. -/
theorem typeBRightTwoRow_excludesTripleSign (n k : ℕ) :
    ExcludesTripleSign (typeATwoRowFDRep n k).ρ := by
  cases k with
  | zero =>
    intro a b c hab hac hbc v hv _
    change v = -v at hv
    have hz : v = 0 := by linear_combination (1 / 2 : ℂ) * hv
    exact hz
  | succ k => exact twoRowDeletionKernel_excludesTripleSign k

end TwoRowTensorCoordinates

end Langlands.RealCoveringGroups
