import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanMultiplicityContainment
import Mathlib.Order.WellFounded
import Mathlib.Algebra.Lie.Matrix
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Int.Interval
import TauCeti.Algebra.Lie.Weights.Central
import TauCeti.Algebra.Lie.Sl2.Basic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SignedWeylFamilies
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCTwoRowPetiteRealization
import Mathlib.Data.Fin.Tuple.Sort
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalHermitianUniqueness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteFamilyExhaustion
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComponentCharacterPetiteTypes
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalCentralQuotient
import Mathlib.Order.Interval.Finset.Fin
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ClassicalCompactPetiteFamilies
import LanglandsLean.RepresentationTheory.RealCoveringGroups.MetaplecticHighestWeightShift
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteCartanConstituents
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteRepresentationIrreducibility

/-! # Symplectic exterior highest weights and petite compact types

Home node: unitary_shimura.type_c_symplectic_petite_table.

Let $K=\operatorname{Sp}(2n,\mathbb R)\cap\operatorname O(2n)$ and let
$M$ be its diagonal sign subgroup. The spherical Weyl multiplicity of
$\tau$ is $\operatorname{Hom}_M(\tau,1)$, with the contragredient normalizer
action. Positive roots are upper triangular in the complexified compact
Lie algebra, with imaginary coordinate phase tangents corresponding to
the diagonal matrix units.
-/

noncomputable section

open Matrix Module Set Representation
open scoped BigOperators TensorProduct Manifold ContDiff MonoidAlgebra Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option quotPrecheck false

attribute [local instance] canonicalComplexRealModule canonicalComplexScalarTower
attribute [local instance] LieRing.ofAssociativeRing


local instance symplecticExteriorTensorModule {ι : Type} [Fintype ι] (j : ℕ) :
    Module ℂ ((⋀[ℂ]^j (ι → ℂ)) ⊗[ℂ] (⋀[ℂ]^j (ι → ℂ))) := TensorProduct.instModule
local instance symplecticExteriorTensorAddCommGroup {ι : Type} [Fintype ι] (j : ℕ) :
    AddCommGroup ((⋀[ℂ]^j (ι → ℂ)) ⊗[ℂ] (⋀[ℂ]^j (ι → ℂ))) := Module.addCommMonoidToAddCommGroup ℂ

section MatrixWeightFacts

variable {ι V : Type*} [Fintype ι] [LinearOrder ι]

local notation "L" => Matrix ι ι ℂ

/-- The upper triangular matrix Lie subalgebra. -/
-- Deliberately unmarked: this is the standard upper triangular matrix Lie subalgebra.
def matrixUpperTriangular : LieSubalgebra ℂ L :=
  lieSubalgebraOfSubalgebra ℂ L (Matrix.blockTriangularSubalgebra ℂ ℂ (id : ι → ι))

/-- The strictly lower triangular matrix Lie subalgebra. -/
-- Deliberately unmarked: this is the standard strictly lower triangular matrix Lie subalgebra.
def matrixStrictLower : LieSubalgebra ℂ L :=
  matrixNegativeSupport (fun i : ι ↦ OrderDual.toDual i)

/-- The strictly lower and upper triangular matrices span the full matrix algebra. -/
theorem matrixStrictLower_sup_upperTriangular :
    (matrixStrictLower (ι := ι)).toSubmodule ⊔ (matrixUpperTriangular (ι := ι)).toSubmodule = ⊤ := by
  apply top_unique; intro A _
  let N : L := Matrix.of (fun i j ↦ if j < i then A i j else 0)
  refine Submodule.mem_sup.mpr ⟨N, ?_, A - N, ?_, by abel⟩
  · intro i j h; change i ≤ j at h; simp [N, not_lt_of_ge h]
  · intro i j h; change j < i at h; simp [N, h]

omit [Fintype ι] in
private theorem single_eq_smul_one (i j : ι) (c : ℂ) :
    Matrix.single i j c = c • Matrix.single i j (1 : ℂ) := by
  rw [Matrix.smul_single, smul_eq_mul, mul_one]

variable [AddCommGroup V] [Module ℂ V] [LieRingModule (Matrix ι ι ℂ) V]
  [LieModule ℂ (Matrix ι ι ℂ) V]

/-- A matrix unit shifts a simultaneous diagonal weight by the corresponding
coordinate difference.

Blueprint: unitary_shimura.type_c_phase_highest_weights
-/
theorem matrixSingle_lie_of_diagonalWeight
    (m : ι → ℤ) (v : V) (hv : ∀ k, ⁅Matrix.single k k (1 : ℂ), v⁆ = (m k : ℂ) • v)
    (i j k : ι) :
    ⁅Matrix.single k k (1 : ℂ), ⁅Matrix.single i j (1 : ℂ), v⁆⁆ =
      (((m + Pi.single i (1 : ℤ) - Pi.single j (1 : ℤ) : ι → ℤ) k : ℤ) : ℂ) •
        ⁅Matrix.single i j (1 : ℂ), v⁆ := by
  have h := matrixDiagonal_lie_single (Pi.single k (1 : ℂ)) i j 1
  rw [Matrix.diagonal_single] at h; rw [leibniz_lie, h, hv, smul_lie, lie_smul, ← add_smul]; congr 1
  simp only [Pi.sub_apply, Pi.add_apply, Int.cast_sub, Int.cast_add]
  by_cases hik : i = k <;> by_cases hjk : j = k <;>
    simp [hik, hjk, eq_comm] <;> ring

local notation "E[" i "," j "]" => Matrix.single i j (1 : ℂ)

/-- Every occurring integral weight of total zero in a finite-dimensional
matrix Lie algebra module yields a nonzero zero-weight vector in the same submodule.

Blueprint: unitary_shimura.type_c_phase_highest_weights
-/
theorem exists_matrix_zeroWeight_of_total_zero [Module.Finite ℂ V]
    (m : ι → ℤ) (ht : ∑ i, m i = 0)
    (U : LieSubmodule ℂ (Matrix ι ι ℂ) V) (v : V) (hv : v ≠ 0) (hvU : v ∈ U)
    (hD : ∀ i, ⁅E[i,i], v⁆ = (m i : ℂ) • v) :
    ∃ u : V, u ∈ U ∧ u ≠ 0 ∧ ∀ i : ι, ⁅E[i,i], u⁆ = 0 := by
  classical
  let W := {m : ι → ℤ // (∑ i, m i = 0) ∧
    ∃ x ∈ U, x ≠ 0 ∧ ∀ i, ⁅E[i,i], x⁆ = (m i : ℂ) • x}
  letI : Nonempty W := ⟨⟨m, ht, v, hvU, hv, hD⟩⟩
  let energy (w : W) := ∑ i, (w.val i).toNat
  let q := Function.argmin energy
  obtain ⟨x, hxU, hx, hdiag⟩ := q.property.2
  refine ⟨x, hxU, hx, ?_⟩
  suffices hq : q.val = 0 by intro i; simpa [hq] using hdiag i
  by_contra hq
  have hn : ∃ i ∈ (Finset.univ : Finset ι), q.val i ≠ 0 := by
    simpa only [Finset.mem_univ, true_and, Pi.zero_apply] using Function.ne_iff.mp hq
  obtain ⟨i, _, hi⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero q.val q.property.1 hn
  obtain ⟨j, _, hj⟩ := Finset.exists_pos_of_sum_zero_of_exists_nonzero
    (fun i ↦ -q.val i)
    (by simpa only [Finset.sum_neg_distrib, neg_zero] using congrArg Neg.neg q.property.1)
    (by simpa only [neg_ne_zero] using hn)
  have hj : q.val j < 0 := neg_pos.mp hj
  have hij : i ≠ j := by intro h; subst j; omega
  let y := ⁅E[j,i], x⁆
  have hy : y ≠ 0 := by
    intro hy
    have hp : (TauCeti.isSl2Triple_matrix_single i j hij).symm.HasPrimitiveVectorWith
        x ((q.val j - q.val i : ℤ) : ℂ) := ⟨hx, by
          rw [neg_lie, sub_lie, hdiag, hdiag, Int.cast_sub, sub_smul, neg_sub], hy⟩
    obtain ⟨k, hk⟩ := hp.exists_nat
    have hk' : q.val j - q.val i = (k : ℤ) := by exact_mod_cast hk
    omega
  let w := q.val + Pi.single j (1 : ℤ) - Pi.single i (1 : ℤ)
  have hw : ∑ l, w l = 0 := by
    simp [w, Finset.sum_add_distrib, Finset.sum_sub_distrib, q.property.1, Pi.single_apply]
  let q' : W := ⟨w, hw, y, U.lie_mem hxU, hy,
    matrixSingle_lie_of_diagonalWeight q.val x hdiag j i⟩
  apply Function.not_lt_argmin energy q'
  change (∑ l, (w l).toNat) < ∑ l, (q.val l).toNat
  apply Finset.sum_lt_sum
  · intro l _
    simp only [w, Pi.add_apply, Pi.sub_apply, Pi.single_apply]
    split_ifs <;> subst_vars <;> first | contradiction | omega
  · refine ⟨i, Finset.mem_univ _, ?_⟩
    simp [w, hij, hij.symm, Pi.single_apply]
    omega

/-- A diagonal matrix acts on a joint diagonal eigenvector by its diagonal character. -/
theorem matrixDiagonal_lie_of_diagonalWeight (a : ι → ℝ) (m : ι → ℤ) (x : V)
    (hv : ∀ i, ⁅Matrix.single i i (1 : ℂ), x⁆ = (m i : ℂ) • x) :
    ⁅diagonal (fun i ↦ (a i : ℂ)), x⁆ = (∑ i, (a i : ℂ) * (m i : ℂ)) • x := by
  rw [← Matrix.sum_single_eq_diagonal, sum_lie, Finset.sum_smul]; apply Finset.sum_congr rfl
  intro i _; rw [single_eq_smul_one, smul_lie, hv, smul_smul]

/-- The central identity matrix gives the same total on every occurring
diagonal weight of an irreducible matrix Lie algebra module.

Blueprint: unitary_shimura.type_c_phase_highest_weights
-/
theorem matrix_diagonalWeight_total_eq [LieModule.IsIrreducible ℂ L V]
    (m m' : ι → ℤ) (v v' : V) (hv : v ≠ 0) (hv' : v' ≠ 0)
    (hD : ∀ i, ⁅Matrix.single i i (1 : ℂ), v⁆ = (m i : ℂ) • v)
    (hD' : ∀ i, ⁅Matrix.single i i (1 : ℂ), v'⁆ = (m' i : ℂ) • v') :
    ∑ i, m i = ∑ i, m' i := by
  let z : LieAlgebra.center ℂ L := ⟨1,
    (LieModule.mem_maxTrivSubmodule ℂ L L (1 : L)).mpr (by
      intro X; simp [Ring.lie_def])⟩
  have hsum (w : ι → ℤ) (x : V)
      (hw : ∀ i, ⁅Matrix.single i i (1 : ℂ), x⁆ = (w i : ℂ) • x) :
      ⁅(z : L), x⁆ = ((∑ i, w i : ℤ) : ℂ) • x := by
    simpa [z, Int.cast_sum] using matrixDiagonal_lie_of_diagonalWeight (fun _ ↦ 1) w x hw
  have H := TauCeti.forall_lie_eq_smul_of_lie_eq_smul ℂ L V z hv (hsum m v hD) v'
  exact_mod_cast smul_left_injective ℂ hv' (H.symm.trans (hsum m' v' hD'))

/-- The upper triangular character determined by the diagonal weight and vanishing upper units. -/
theorem matrixUpperTriangular_lie_of_diagonalWeight (m : ι → ℤ) (v : V)
    (hv : ∀ i, ⁅Matrix.single i i (1 : ℂ), v⁆ = (m i : ℂ) • v)
    (hkill : ∀ i j : ι, i < j → ⁅Matrix.single i j (1 : ℂ), v⁆ = 0)
    (B : L) (hB : B ∈ (matrixUpperTriangular (ι := ι))) :
    ⁅B, v⁆ = (∑ i, B i i * (m i : ℂ)) • v := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single B]
  rw [sum_lie, Finset.sum_smul]; apply Finset.sum_congr rfl; intro i _
  rw [sum_lie, Finset.sum_eq_single i]
  · rw [single_eq_smul_one, smul_lie, hv, smul_smul]
  · intro j _ hij
    rcases lt_or_gt_of_ne hij with h | h
    · rw [show B i j = 0 from hB h, Matrix.single_zero, zero_lie]
    · rw [single_eq_smul_one, smul_lie, hkill i j h, smul_zero]
  · simp

/-- The strictly lower triangular matrices have the indicated negative adjoint weights. -/
theorem matrixStrictLower_le_iSup_diagonal (a : ι → ℝ) : (matrixStrictLower (ι := ι)).toSubmodule ≤
      ⨆ ij : {ij : ι × ι // ij.2 < ij.1},
        (LieModule.toEnd ℂ L L (diagonal (fun i ↦ (a i : ℂ)))).eigenspace
          (-((a ij.val.2 : ℂ) - (a ij.val.1 : ℂ))) := by
  intro X hX; rw [Matrix.matrix_eq_sum_single X]; apply Submodule.sum_mem; intro i _
  apply Submodule.sum_mem; intro j _
  by_cases h : j < i
  · apply Submodule.mem_iSup_of_mem (⟨(i, j), h⟩ : {ij : ι × ι // ij.2 < ij.1})
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅diagonal (fun i ↦ (a i : ℂ)), Matrix.single i j (X i j)⁆ = -((a j : ℂ) - (a i : ℂ)) • _
    rw [matrixDiagonal_lie_single, neg_sub]
  · have hz : X i j = 0 := hX i j (le_of_not_gt h)
    rw [hz, Matrix.single_zero]; exact Submodule.zero_mem _

end MatrixWeightFacts

section MixedExteriorWeights

variable {ι : Type} [Fintype ι] [LinearOrder ι]

local notation "KC" => symplecticOrthogonalSubgroup ι
local notation "W[" j "]" => (⋀[ℂ]^j (ι → ℂ))
local notation "V[" j "]" => (W[j] ⊗[ℂ] W[j])
local notation "C" => (symplecticOrthogonalComplexMatrix (ι := ι))
local notation "Q" => (typeCConjugateComplexMatrix (ι := ι))
local notation "β" => (typeCCompactCoordinatePhase (ι := ι))
local notation "b[" j "]" => Basis.tensorProduct
  (Basis.exteriorPower j (Pi.basisFun ℂ ι)) (Basis.exteriorPower j (Pi.basisFun ℂ ι))

/-- The conjugate defining action negates the weight of a coordinate phase. -/
theorem typeC_conjugateCoordinatePhase_weight (p : ι) (t : ℝ) (i : ι) :
    (Q (β p t)).toLin' (Pi.basisFun ℂ ι i) =
      Complex.exp (((-(if i = p then (1 : ℤ) else 0) : ℤ) : ℂ) *
        Complex.I * (t : ℂ)) • Pi.basisFun ℂ ι i := by
  funext a
  have h := congrArg (starRingEnd ℂ) (congrFun (typeCCoordinateRotation_weights p t i) a)
  by_cases hai : a = i <;> by_cases hip : i = p <;>
    simpa [typeCConjugateComplexMatrix, typeCCompactCoordinatePhase, typeCCompactPhases,
      Matrix.toLin'_apply, Pi.basisFun_apply, Matrix.mulVec_single_one,
      Matrix.col_apply, Pi.single_apply, hai, hip, apply_ite, map_mul,
      ← Complex.exp_conj, mul_neg, neg_mul] using h

/-- A mixed exterior basis tensor has phase weight equal to the indicator
of the second subset minus the indicator of the first subset.

Blueprint: unitary_shimura.type_c_mixed_exterior_tensor
-/
theorem typeC_mixedExteriorTensor_apply_phase_basis (j : ℕ)
    (S T : powersetCard ι j) (p : ι) (t : ℝ) :
    symplecticCompactMixedExteriorTensorRepresentation j (β p t) (b[j] (S,T)) =
      Complex.exp ((-Complex.I * ((((if p ∈ T.val then (1 : ℤ) else 0) -
        (if p ∈ S.val then 1 else 0)) : ℤ) : ℂ)) * (t : ℂ)) • b[j] (S,T) := by
  let m (i : ι) : ℤ := if i = p then 1 else 0
  have h := exteriorTensorProduct_eigenbasis_of_diagonal_curves j
    (Pi.basisFun ℂ ι) (Pi.basisFun ℂ ι) (C (β p t)).toLin' (Q (β p t)).toLin'
    m (-m) t (typeCCoordinateRotation_weights p t) (typeC_conjugateCoordinatePhase_weight p t) (S,T)
  dsimp only [Pi.neg_apply] at h
  rw [Finset.sum_neg_distrib, typeC_sum_coordinateIndicator, typeC_sum_coordinateIndicator] at h
  change TensorProduct.map (exteriorPower.map j (C (β p t)).toLin')
    (exteriorPower.map j (Q (β p t)).toLin') (b[j] (S,T)) = _
  rw [h]
  congr 2
  push_cast
  ring

/-- The mixed exterior basis tensor indexed by disjoint subsets belongs
to the contraction kernel.

Blueprint: unitary_shimura.type_c_mixed_exterior_tensor
-/
theorem typeC_mixedExteriorTensor_basis_mem_contractionKer (k : ℕ)
    (S T : powersetCard ι (k + 1)) (h : Disjoint S.val T.val) :
    b[k+1] (S,T) ∈ (typeC_mixedExteriorTensorContraction k).ker := by
  apply (Representation.IntertwiningMap.mem_ker _ _ _ _).mpr
  let x (i : Fin (k+1)) := Pi.basisFun ℂ ι (powersetCard.ofFinEmbEquiv.symm S i)
  let y (i : Fin (k+1)) := Pi.basisFun ℂ ι (powersetCard.ofFinEmbEquiv.symm T i)
  rw [Basis.tensorProduct_apply', exteriorPower.basis_apply, exteriorPower.basis_apply]
  change exteriorPowerContraction (dotProductBilin ℂ ℂ) k
    (exteriorPower.ιMulti ℂ (k+1) x ⊗ₜ[ℂ] exteriorPower.ιMulti ℂ (k+1) y) = 0
  rw [exteriorPowerContraction_ιMulti_tmul]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  have hS := (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S _).mp ⟨i,rfl⟩
  have hT := (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T _).mp ⟨j,rfl⟩
  have hne : powersetCard.ofFinEmbEquiv.symm S i ≠ powersetCard.ofFinEmbEquiv.symm T j :=
    fun he ↦ Finset.disjoint_left.mp h hS (he.symm ▸ hT)
  simp [x, y, dotProductBilin, Pi.basisFun_apply, hne]

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace ↥(symplecticOrthogonalSubgroup ι)]
  [ChartedSpace H ↥(symplecticOrthogonalSubgroup ι)]

/-- The actual differential of a coordinate phase has the weight of the
mixed exterior basis tensor.

Blueprint: unitary_shimura.type_c_mixed_exterior_tensor
-/
theorem typeC_mixedExteriorTensor_differential_phase_basis (j : ℕ)
    (hV : Module.Finite ℂ V[j])
    (hρ : IsSmoothFiniteRepresentation (I := I) hV
      (symplecticCompactMixedExteriorTensorRepresentation (ι := ι) j))
    (p : ι) (hp : ContMDiff 𝓘(ℝ, ℝ) I ∞ (β p)) (S T : powersetCard ι j) :
    let m : ℤ := (if p ∈ T.val then 1 else 0) - (if p ∈ S.val then 1 else 0)
    finiteRepresentationDifferential hV _ hρ (rootCompactGenerator (β p)
      (typeCCompactCoordinatePhase_zero p)) (b[j] (S,T)) =
        (-Complex.I * (m : ℂ)) • b[j] (S,T) := by
  intro m
  exact finiteRepresentationDifferential_apply_of_exponential_curve hV _ hρ (β p) hp
    (typeCCompactCoordinatePhase_zero p) (b[j] (S,T)) (-Complex.I * (m : ℂ))
    (typeC_mixedExteriorTensor_apply_phase_basis j S T p)


omit [TopologicalSpace ↥(symplecticOrthogonalSubgroup ι)]
  [ChartedSpace H ↥(symplecticOrthogonalSubgroup ι)] in
private theorem mixedExteriorTensor_positive_shift_excluded
    (k : ℕ) (m : ι → ℤ) (hm : ∀ i, m i = -1 ∨ m i = 0 ∨ m i = 1)
    (hcard : (Finset.univ.filter fun i ↦ m i = 1).card = k)
    (i j : ι) (hij : i ≠ j) (horder : m j ≤ m i)
    (S T : powersetCard ι k) :
    ¬ ∀ p, m p + (Pi.single i (1 : ℤ) : ι → ℤ) p - (Pi.single j (1 : ℤ) : ι → ℤ) p =
      (if p ∈ T.val then 1 else 0) - (if p ∈ S.val then 1 else 0) := by
  intro h
  have hbound (p : ι) : |(if p ∈ T.val then (1 : ℤ) else 0) -
      (if p ∈ S.val then 1 else 0)| ≤ 1 := by
    split_ifs <;> norm_num
  have hi := hbound i
  have hj := hbound j
  rw [← h i] at hi
  rw [← h j] at hj
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm] at hi hj
  obtain ⟨hzi, hzj⟩ : m i = 0 ∧ m j = 0 := by
    rw [abs_le] at hi hj
    omega
  let P := Finset.univ.filter fun p ↦ m p = 1
  have hsub : insert i P ⊆ T.val := by
    intro p hp
    have he := h p
    have hp' : p = i ∨ m p = 1 := by simpa only
      [Finset.mem_insert, P, Finset.mem_filter, Finset.mem_univ, true_and] using hp
    by_contra hn
    by_cases hpi : p = i
    · subst p
      simp [Pi.single_apply, hij, Ne.symm hij, hzi, hn] at he <;> split_ifs at he <;> omega
    · have hmp : m p = 1 := hp'.resolve_left hpi
      have hpj : p ≠ j := by intro hpj; subst p; omega
      simp [Pi.single_apply, hpi, Ne.symm hpi, hpj, Ne.symm hpj, hmp, hn] at he <;>
        split_ifs at he <;> omega
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp [P, hzi]), show P.card = k from hcard,
    powersetCard.card_eq T] at hc
  omega

/-- Every decreasing integral weight with exactly $k+1$ entries of each
sign and remaining entries zero is a highest weight of the mixed exterior
contraction kernel, with respect to the diagonal phase convention.

Blueprint: unitary_shimura.type_c_mixed_exterior_tensor
-/
theorem exists_typeC_mixedExterior_highestWeight_basis
    (k : ℕ) (hV : Module.Finite ℂ V[k+1])
    (hρ : IsSmoothFiniteRepresentation (I := I) hV
      (symplecticCompactMixedExteriorTensorRepresentation (ι := ι) (k+1)))
    (hs : ∀ p, ContMDiff 𝓘(ℝ, ℝ) I ∞ (β p))
    (d : Matrix ι ι ℂ →ₗ⁅ℂ⁆ Module.End ℂ V[k+1])
    (hd : ∀ i v, d (Matrix.single i i 1) v = Complex.I • finiteRepresentationDifferential
      hV _ hρ (rootCompactGenerator (β i) (typeCCompactCoordinatePhase_zero i)) v)
    (m : ι → ℤ) (hm : ∀ p, m p = -1 ∨ m p = 0 ∨ m p = 1) (hm' : Antitone m)
    (hp : (Finset.univ.filter fun p ↦ m p = 1).card = k+1)
    (hn : (Finset.univ.filter fun p ↦ m p = -1).card = k+1) :
    ∃ v : V[k+1], v ≠ 0 ∧ v ∈ (typeC_mixedExteriorTensorContraction k).ker ∧
      (∀ p, d (Matrix.single p p 1) v = (m p : ℂ) • v) ∧
      ∀ i j : ι, i < j → d (Matrix.single i j 1) v = 0 := by
  let S : powersetCard ι (k+1) := ⟨_, hn⟩
  let T : powersetCard ι (k+1) := ⟨_, hp⟩
  have hST : Disjoint S.val T.val := by
    rw [Finset.disjoint_left]
    intro p hp' hn'
    have ha : m p = -1 := (Finset.mem_filter.mp hp').2
    have hb : m p = 1 := (Finset.mem_filter.mp hn').2
    omega
  let v := b[k+1] (S,T)
  have hD (p : ι) : d (Matrix.single p p 1) v = (m p : ℂ) • v := by
    rw [hd, show finiteRepresentationDifferential hV _ hρ (rootCompactGenerator (β p)
      (typeCCompactCoordinatePhase_zero p)) v = _ from
        typeC_mixedExteriorTensor_differential_phase_basis (k+1) hV hρ p (hs p) S T,
      smul_smul]
    have he : (if p ∈ T.val then (1 : ℤ) else 0) - (if p ∈ S.val then 1 else 0) = m p := by
      rcases hm p with h | h | h <;> simp [S, T, h]
    rw [he, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  refine ⟨v, Basis.ne_zero _ _, typeC_mixedExteriorTensor_basis_mem_contractionKer k S T hST,
    hD, ?_⟩
  let : LieRingModule (Matrix ι ι ℂ) V[k+1] := LieRingModule.compLieHom _ d
  let : LieModule ℂ (Matrix ι ι ℂ) V[k+1] := LieModule.compLieHom _ d
  intro i j hij
  by_contra hne
  let w := m + Pi.single i (1 : ℤ) - Pi.single j (1 : ℤ)
  have hvD (p : ι) : ⁅Matrix.single p p (1 : ℂ), v⁆ = (m p : ℂ) • v := hD p
  have hw (p : ι) : d (Matrix.single p p 1) (d (Matrix.single i j 1) v) =
      (w p : ℂ) • d (Matrix.single i j 1) v :=
    matrixSingle_lie_of_diagonalWeight m v hvD i j p
  obtain ⟨⟨U,V⟩, hUV⟩ := Finsupp.ne_iff.mp (b[k+1].repr.map_ne_zero_iff.mpr hne)
  have hweight (p : ι) : w p = (if p ∈ V.val then 1 else 0) - (if p ∈ U.val then 1 else 0) :=
    Int.cast_injective (eigenvalue_eq_of_basis_coefficient b[k+1] (d (Matrix.single p p 1))
      (fun a ↦ (((if p ∈ a.2.val then (1 : ℤ) else 0) -
        (if p ∈ a.1.val then 1 else 0) : ℤ) : ℂ))
      (fun a ↦ by
        rw [hd, typeC_mixedExteriorTensor_differential_phase_basis (k+1) hV hρ p (hs p) a.1 a.2]
        simp only [smul_smul, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul])
      _ _ (hw p) (U,V) hUV).symm
  exact mixedExteriorTensor_positive_shift_excluded (k+1) m hm hp i j hij.ne (hm' hij.le)
    U V hweight

end MixedExteriorWeights

end Langlands.RealCoveringGroups
