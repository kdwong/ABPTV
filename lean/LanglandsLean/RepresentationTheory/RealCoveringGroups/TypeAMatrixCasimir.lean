import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalCasimirObstruction
import Mathlib.Data.Matrix.Basis
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! # Evaluation of the trace Casimir in type A -/

noncomputable section

open scoped BigOperators

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

private theorem sum_matrix_pairs {J A : Type*} [Fintype J] [LinearOrder J] [AddCommMonoid A]
    (f : J → J → A) :
    (∑ i, ∑ j, f i j) = (∑ i, f i i) + ∑ i, ∑ j with i < j, (f i j + f j i) := by
  classical
  have hrow (i : J) : (∑ j, f i j) =
      f i i + (∑ j with i < j, f i j) + ∑ j with j < i, f i j := by
    calc
      _ = ∑ j, ((if j = i then f i j else 0) + (if i < j then f i j else 0) +
          (if j < i then f i j else 0)) := by
        apply Finset.sum_congr rfl
        intro j _
        rcases lt_trichotomy j i with h | rfl | h
        · simp [h, h.ne, h.not_gt]
        · simp
        · simp [h, h.ne', h.not_gt]
      _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_filter]
  have hlo : (∑ i, ∑ j with j < i, f i j) = ∑ i, ∑ j with i < j, f j i := by
    simp_rw [Finset.sum_filter]
    exact Finset.sum_comm
  calc
    _ = (∑ i, f i i) + (∑ i, ∑ j with i < j, f i j) + ∑ i, ∑ j with j < i, f i j := by
      simp_rw [hrow, Finset.sum_add_distrib]
    _ = _ := by simp_rw [hlo, Finset.sum_add_distrib, add_assoc]

/-- The quadratic element of the real general linear Lie algebra for
the trace pairing.

Blueprint: unitary_shimura.type_a_matrix_casimir
-/
def typeAMatrixCasimir (J : Type*) [Fintype J] [DecidableEq J] :
    UniversalEnvelopingAlgebra ℝ (Matrix J J ℝ) :=
  ∑ i, ∑ j, UniversalEnvelopingAlgebra.ι ℝ (Matrix.single i j 1 : Matrix J J ℝ) *
    UniversalEnvelopingAlgebra.ι ℝ (Matrix.single j i 1 : Matrix J J ℝ)

/-- The trace Casimir evaluates by the diagonal character and the
sum of the positive roots at an upper triangular evaluation functional.

Blueprint: unitary_shimura.type_a_matrix_casimir
-/
theorem typeAMatrixCasimir_evaluation {J V : Type*} [Fintype J] [LinearOrder J]
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (d : Matrix J J ℝ →ₗ⁅ℝ⁆ Module.End ℂ V) (F : V →ₗ[ℂ] ℂ) (a : J → ℂ)
    (hdiag : ∀ i v, F (d (Matrix.single i i 1) v) = a i * F v)
    (hup : ∀ i j, i < j → ∀ v, F (d (Matrix.single i j 1) v) = 0) (v : V) :
    F (UniversalEnvelopingAlgebra.lift ℝ d (typeAMatrixCasimir J) v) =
      ((∑ i, a i ^ 2) - ∑ i, ∑ j with i < j, (a i - a j)) * F v := by
  let E (i j : J) : Matrix J J ℝ := Matrix.single i j 1
  have hpair (i j : J) (hij : i < j) :
      F (d (E i j) (d (E j i) v)) + F (d (E j i) (d (E i j) v)) =
        -(a i - a j) * F v := by
    have hbracket : ⁅E i j, E j i⁆ = E i i - E j j := by
      simp only [E, Ring.lie_def, Matrix.single_mul_single_same, one_mul]
    have hl : d (E i i - E j j) = d (E i j) * d (E j i) - d (E j i) * d (E i j) := by
      rw [← hbracket, d.map_lie, Ring.lie_def]
    have heq := congrArg (fun u : Module.End ℂ V ↦ F (u v)) hl
    simp only [map_sub, LinearMap.sub_apply, Module.End.mul_apply, E, hdiag, hup i j hij,
      zero_sub] at heq
    rw [hup i j hij, zero_add, neg_mul, sub_mul, heq, neg_neg]
  calc
    _ = ∑ i, ∑ j, F (d (E i j) (d (E j i) v)) := by
      simp only [typeAMatrixCasimir, map_sum, map_mul, LinearMap.sum_apply,
        UniversalEnvelopingAlgebra.lift_ι_apply, Module.End.mul_apply, E]
    _ = (∑ i, a i ^ 2 * F v) + ∑ i, ∑ j with i < j, -(a i - a j) * F v := by
      rw [sum_matrix_pairs]
      congr 1
      · apply Finset.sum_congr rfl
        intro i _
        simp only [E, hdiag, pow_two, mul_assoc]
      · apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j hj
        exact hpair i j (Finset.mem_filter.mp hj).2
    _ = _ := by
      rw [sub_mul]
      simp_rw [neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul, sub_eq_add_neg]

/-- The diagonal coordinates of half the sum of the positive roots
of the general linear Lie algebra. -/
def typeAPositiveRootHalfSum {J : Type*} [Fintype J] [LinearOrder J] (i : J) : ℝ :=
  ((∑ j with i < j, (1 : ℝ)) - (∑ j with j < i, (1 : ℝ))) / 2

private theorem sum_typeAPositiveRootValues {J : Type*} [Fintype J] [LinearOrder J]
    (a : J → ℝ) :
    (∑ i, ∑ j with i < j, (a i - a j)) = ∑ i, (2 * typeAPositiveRootHalfSum i) * a i := by
  have hswap : (∑ i, ∑ j with i < j, a j) = ∑ i, ∑ j with j < i, a i := by
    simp_rw [Finset.sum_filter]
    exact Finset.sum_comm
  simp_rw [Finset.sum_sub_distrib]
  rw [hswap, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have h : 2 * typeAPositiveRootHalfSum i =
      (∑ j with i < j, (1 : ℝ)) - ∑ j with j < i, (1 : ℝ) := by
    unfold typeAPositiveRootHalfSum
    ring
  rw [h, sub_mul, Finset.sum_mul, Finset.sum_mul]
  simp only [one_mul]

/-- At a normalized diagonal character, the trace Casimir evaluates by
the difference of the squared parameter and positive half-sum norms.

Blueprint: unitary_shimura.type_a_matrix_casimir
-/
theorem typeAMatrixCasimir_evaluation_of_normalized_diagonal {J V : Type*}
    [Fintype J] [LinearOrder J] [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (d : Matrix J J ℝ →ₗ⁅ℝ⁆ Module.End ℂ V) (F : V →ₗ[ℂ] ℂ) (ν : J → ℝ)
    (hdiag : ∀ i v, F (d (Matrix.single i i 1) v) =
      ((ν i + typeAPositiveRootHalfSum i : ℝ) : ℂ) * F v)
    (hup : ∀ i j, i < j → ∀ v, F (d (Matrix.single i j 1) v) = 0) (v : V) :
    F (UniversalEnvelopingAlgebra.lift ℝ d (typeAMatrixCasimir J) v) =
      (↑(∑ i, (ν i ^ 2 - typeAPositiveRootHalfSum i ^ 2)) : ℂ) * F v := by
  let a (i : J) := ν i + typeAPositiveRootHalfSum i
  have hra : (∑ i, a i ^ 2) - (∑ i, ∑ j with i < j, (a i - a j)) =
      ∑ i, (ν i ^ 2 - typeAPositiveRootHalfSum i ^ 2) := by
    rw [sum_typeAPositiveRootValues, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [a]
    ring
  have hca := congrArg (fun u : ℝ ↦ (u : ℂ)) hra
  push_cast at hca
  rw [typeAMatrixCasimir_evaluation d F (fun i ↦ (a i : ℂ)) hdiag hup v, hca]
  push_cast
  rfl

local notation "Pairs[" J "]" => {p : J × J // Prod.fst p < Prod.snd p}

private def typeAMatrixRoot {J : Type*} (p : J × J) : (J → ℝ) →ₗ[ℝ] ℝ where
  toFun u := u p.1 - u p.2
  map_add' u v := by
    change (u p.1 + v p.1) - (u p.2 + v p.2) = (u p.1 - u p.2) + (v p.1 - v p.2)
    ring
  map_smul' c u := by
    change c * u p.1 - c * u p.2 = c * (u p.1 - u p.2)
    ring

private def typeAPositiveRootEmbedding (J : Type*) [LinearOrder J] :
    Pairs[J] ↪ ((J → ℝ) →ₗ[ℝ] ℝ) where
  toFun p := typeAMatrixRoot p.val
  inj' := by
    intro p q h
    let u : J → ℝ := Pi.single p.val.1 1
    let v : J → ℝ := Pi.single p.val.2 1
    have hp₁ := LinearMap.congr_fun h u
    have hp₂ := LinearMap.congr_fun h v
    change u p.val.1 - u p.val.2 = u q.val.1 - u q.val.2 at hp₁
    change v p.val.1 - v p.val.2 = v q.val.1 - v q.val.2 at hp₂
    have hpne : p.val.1 ≠ p.val.2 := ne_of_lt p.property
    have h₁ : p.val.1 = q.val.1 := by
      by_contra hn
      by_cases ht : p.val.1 = q.val.2
      · norm_num [u, Pi.single_apply, hpne, hpne.symm, hn, Ne.symm hn,
          if_pos ht, if_pos ht.symm] at hp₁
      · norm_num [u, Pi.single_apply, hpne, hpne.symm, hn, Ne.symm hn, ht, Ne.symm ht] at hp₁
    have h₂ : p.val.2 = q.val.2 := by
      by_contra hn
      have ht : p.val.2 ≠ q.val.1 := hpne.symm.trans_eq h₁
      norm_num [v, Pi.single_apply, hpne, hpne.symm, hn, Ne.symm hn, ht, ht.symm] at hp₂
    exact Subtype.ext (Prod.ext h₁ h₂)

/-- The positive roots of the upper triangular type A Borel in diagonal
coordinates. -/
def typeAMatrixPositiveRoots (J : Type*) [Fintype J] [LinearOrder J] :
    Finset ((J → ℝ) →ₗ[ℝ] ℝ) :=
  Finset.univ.map (typeAPositiveRootEmbedding J)

/-- The half-sum of the actual upper triangular roots has the stated
diagonal coordinates.

Blueprint: unitary_shimura.type_a_matrix_casimir
-/
theorem typeAMatrixPositiveRoots_halfSum_coordinate {J : Type*} [Fintype J] [LinearOrder J]
    (k : J) :
    ((1 / 2 : ℝ) • (∑ α ∈ typeAMatrixPositiveRoots J, α)) (Pi.single k 1) =
      typeAPositiveRootHalfSum k := by
  let u : J → ℝ := Pi.single k 1
  let f (p : J × J) := u p.1 - u p.2
  have hfilter := Finset.sum_subtype_eq_sum_filter (s := (Finset.univ : Finset (J × J))) f
    (p := fun p : J × J ↦ p.1 < p.2)
  rw [Finset.subtype_univ, Finset.sum_filter, Fintype.sum_prod_type] at hfilter
  have hsum := sum_typeAPositiveRootValues u
  simp_rw [Finset.sum_filter] at hsum
  calc
    _ = (1 / 2 : ℝ) * ∑ p : Pairs[J], f p.val := by
      unfold typeAMatrixPositiveRoots
      rw [Finset.sum_map]
      simp only [LinearMap.smul_apply, smul_eq_mul, LinearMap.sum_apply]
      rfl
    _ = (1 / 2 : ℝ) * ∑ i, (2 * typeAPositiveRootHalfSum i) * u i := by
      rw [hfilter]
      exact congrArg ((1 / 2 : ℝ) * ·) hsum
    _ = _ := by
      simp [u, Pi.single_apply, mul_ite]

/-- The skew trace-normalized directions indexed by ordered pairs. -/
def typeACasimirCompactMatrix {J : Type*} [LinearOrder J] (p : Pairs[J]) : Matrix J J ℝ :=
  (Real.sqrt 2)⁻¹ • (Matrix.single p.val.1 p.val.2 1 - Matrix.single p.val.2 p.val.1 1)

/-- The symmetric trace-normalized directions, including the diagonal. -/
def typeACasimirNoncompactMatrix {J : Type*} [LinearOrder J] : J ⊕ Pairs[J] → Matrix J J ℝ
  | .inl i => Matrix.single i i 1
  | .inr p => (Real.sqrt 2)⁻¹ • (Matrix.single p.val.1 p.val.2 1 + Matrix.single p.val.2 p.val.1 1)

/-- The trace Casimir is the signed quadratic element for the standard
trace-normalized symmetric and skew directions.

Blueprint: unitary_shimura.type_a_matrix_casimir
-/
theorem typeAMatrixCasimir_eq_cartanSignedQuadraticElement (J : Type*)
    [Fintype J] [LinearOrder J] :
    typeAMatrixCasimir J = cartanSignedQuadraticElement
      (typeACasimirCompactMatrix (J := J)) (typeACasimirNoncompactMatrix (J := J)) := by
  let U := UniversalEnvelopingAlgebra ℝ (Matrix J J ℝ)
  let e (i j : J) : U := UniversalEnvelopingAlgebra.ι ℝ (Matrix.single i j 1 : Matrix J J ℝ)
  have hs : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← pow_two, inv_pow, Real.sq_sqrt (by norm_num)]
  have hsq (x : U) : ((Real.sqrt 2)⁻¹ • x) ^ 2 = (2 : ℝ)⁻¹ • (x ^ 2) := by
    rw [pow_two, smul_mul_assoc, mul_smul_comm, smul_smul, hs, ← pow_two]
  have hcross (x y : U) : (x + y) ^ 2 - (x - y) ^ 2 = (2 : ℝ) • (x * y + y * x) := by
    simp only [pow_two, add_mul, mul_add, sub_mul, mul_sub, two_smul]
    abel
  have hp (p : Pairs[J]) :
      (UniversalEnvelopingAlgebra.ι ℝ (typeACasimirNoncompactMatrix (.inr p))) ^ 2 -
      (UniversalEnvelopingAlgebra.ι ℝ (typeACasimirCompactMatrix p)) ^ 2 =
      e p.val.1 p.val.2 * e p.val.2 p.val.1 + e p.val.2 p.val.1 * e p.val.1 p.val.2 := by
    simp only [typeACasimirNoncompactMatrix, typeACasimirCompactMatrix, map_smul,
      map_add, map_sub, e, hsq, ← smul_sub, hcross, smul_smul,
      inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]
  let f (p : J × J) := e p.1 p.2 * e p.2 p.1 + e p.2 p.1 * e p.1 p.2
  have hfilter := Finset.sum_subtype_eq_sum_filter (s := (Finset.univ : Finset (J × J))) f
    (p := fun p : J × J ↦ p.1 < p.2)
  rw [Finset.subtype_univ, Finset.sum_filter, Fintype.sum_prod_type] at hfilter
  unfold cartanSignedQuadraticElement
  rw [Fintype.sum_sum_type, add_sub_assoc, ← Finset.sum_sub_distrib]
  simp_rw [hp]
  change (∑ i, ∑ j, e i j * e j i) = (∑ i, e i i ^ 2) + ∑ p : Pairs[J], f p.val
  rw [hfilter, sum_matrix_pairs]
  simp only [pow_two, Finset.sum_filter, f]

end Langlands.RealCoveringGroups
