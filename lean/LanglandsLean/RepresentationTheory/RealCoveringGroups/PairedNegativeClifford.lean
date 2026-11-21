import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorEndomorphismGeneration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CliffordSpinExteriorAction
import Mathlib.LinearAlgebra.CliffordAlgebra.EvenEquiv
import Mathlib.Data.Sum.Order

/-! # The Clifford algebra of the paired negative coordinate form

For each ordered pair of original coordinates $x,y$, write
$u=x+iy$ and $v=-x+iy$. Then $vu=-x^2-y^2$. The two
isotropic coordinate vectors act by exterior multiplication and
contraction, respectively. Their Clifford action is therefore the
full endomorphism algebra of the exterior space.
-/

noncomputable section

open CliffordAlgebra LinearMap Module

namespace Langlands.RealCoveringGroups

variable (I : Type*) [Fintype I] [LinearOrder I]

local notation "U" => (I → ℂ)
local notation "V" => (I ⊕ I → ℂ)
local notation "b" => Pi.basisFun ℂ I
local notation "Q" => QuadraticMap.weightedSumSquares ℂ (fun _ : I ⊕ I ↦ (-1 : ℂ))

private def pairedCreationCoordinates : V →ₗ[ℂ] U :=
  LinearMap.pi fun i ↦ LinearMap.proj (Sum.inl i) + Complex.I • LinearMap.proj (Sum.inr i)

private def pairedContractionCoordinates : V →ₗ[ℂ] U :=
  LinearMap.pi fun i ↦ -LinearMap.proj (Sum.inl i) + Complex.I • LinearMap.proj (Sum.inr i)

private def coordinatePairing : U →ₗ[ℂ] Module.Dual ℂ U :=
  ∑ i : I, (LinearMap.proj i).smulRight ((Pi.basisFun ℂ I).coord i)

private theorem coordinatePairing_apply (x y : U) :
    coordinatePairing I x y = ∑ i : I, x i * y i := by
  classical
  simp [coordinatePairing, LinearMap.sum_apply, smul_eq_mul, Basis.coord_apply]

private theorem coordinatePairing_basis (i : I) :
    coordinatePairing I (b i) = (Pi.basisFun ℂ I).coord i := by
  apply LinearMap.ext
  intro x
  rw [coordinatePairing_apply]
  simp [Pi.basisFun_apply, Pi.single_apply, Basis.coord_apply]

private theorem pairedQuadratic_apply (x : V) :
    Q x = coordinatePairing I (pairedContractionCoordinates I x) (pairedCreationCoordinates I x) -
      (0 : V →ₗ[ℂ] ℂ) x ^ 2 := by
  classical
  rw [coordinatePairing_apply]
  simp only [QuadraticMap.weightedSumSquares_apply, Fintype.sum_sum_type, neg_one_smul,
    LinearMap.zero_apply, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change -(x (.inl i) * x (.inl i)) + -(x (.inr i) * x (.inr i)) =
    (-x (.inl i) + Complex.I * x (.inr i)) * (x (.inl i) + Complex.I * x (.inr i))
  linear_combination -(x (.inr i)) ^ 2 * Complex.I_mul_I

omit [Fintype I] [LinearOrder I] in
private theorem exists_pairedCoordinates (u v : U) :
    ∃ x : V, pairedCreationCoordinates I x = u ∧ pairedContractionCoordinates I x = v := by
  let x : V := Sum.elim (fun i ↦ (u i - v i) / 2) (fun i ↦ -Complex.I * (u i + v i) / 2)
  have hx (i : I) : Complex.I * x (.inr i) = (u i + v i) / 2 := by
    change Complex.I * (-Complex.I * (u i + v i) / 2) = (u i + v i) / 2
    calc
      _ = -(Complex.I * Complex.I) * (u i + v i) / 2 := by ring
      _ = _ := by rw [Complex.I_mul_I, neg_neg, one_mul]
  refine ⟨x, ?_, ?_⟩
  · funext i
    change (u i - v i) / 2 + Complex.I * x (.inr i) = u i
    rw [hx]
    ring
  · funext i
    change -((u i - v i) / 2) + Complex.I * x (.inr i) = v i
    rw [hx]
    ring

/-- The Clifford action for the negative form on two copies of the
coordinate set, in the indicated isotropic coordinates. -/
def pairedNegativeCliffordExteriorAction :
    CliffordAlgebra Q →ₐ[ℂ] Module.End ℂ (ExteriorAlgebra ℂ U) :=
  cliffordSpinExteriorAction Q (pairedCreationCoordinates I)
    ((coordinatePairing I).comp (pairedContractionCoordinates I)) 0 (pairedQuadratic_apply I)

private theorem pairedNegativeCliffordExteriorAction_ι (x : V) :
    pairedNegativeCliffordExteriorAction I (CliffordAlgebra.ι Q x) =
      exteriorCreationContraction (pairedCreationCoordinates I x)
        (coordinatePairing I (pairedContractionCoordinates I x)) := by
  simp [pairedNegativeCliffordExteriorAction, cliffordSpinExteriorAction_ι]

/-- The negative coordinate form in even dimension has the stated
endomorphism realization by exterior multiplication and contraction. -/
def pairedNegativeCliffordExteriorEquiv :
    CliffordAlgebra Q ≃ₐ[ℂ] Module.End ℂ (ExteriorAlgebra ℂ U) := by
  let a := (Pi.basisFun ℂ (I ⊕ I)).reindex (toLex : (I ⊕ I) ≃ (I ⊕ₗ I))
  let F := pairedNegativeCliffordExteriorAction I
  have h : Fintype.card (I ⊕ₗ I) = 2 * Fintype.card I := by
    rw [← Fintype.card_congr (toLex : (I ⊕ I) ≃ (I ⊕ₗ I)), Fintype.card_sum, two_mul]
  refine cliffordExteriorActionEquiv b a h Q F ?_ ?_
  · intro i
    obtain ⟨x, hx, hy⟩ := exists_pairedCoordinates I (b i) 0
    refine ⟨CliffordAlgebra.ι Q x, ?_⟩
    change pairedNegativeCliffordExteriorAction I (CliffordAlgebra.ι Q x) = _
    rw [pairedNegativeCliffordExteriorAction_ι, hx, hy, map_zero]
    simp [exteriorCreationContraction]
  · intro i
    obtain ⟨x, hx, hy⟩ := exists_pairedCoordinates I 0 (b i)
    refine ⟨CliffordAlgebra.ι Q x, ?_⟩
    change pairedNegativeCliffordExteriorAction I (CliffordAlgebra.ι Q x) = _
    rw [pairedNegativeCliffordExteriorAction_ι, hx, hy, coordinatePairing_basis]
    simp [exteriorCreationContraction]

private theorem pairedNegativeCliffordExteriorEquiv_apply (x : CliffordAlgebra Q) :
    pairedNegativeCliffordExteriorEquiv I x = pairedNegativeCliffordExteriorAction I x := rfl

local notation "Ue" => ExteriorAlgebra ℂ U
local notation "EndU" => Module.End ℂ Ue
local notation "P" => (exteriorParity : EndU)
local notation "Q₁" => CliffordAlgebra.EquivEven.Q' Q

private theorem pairedAugmentedQuadratic_apply (z : V × ℂ) :
    Q₁ z = coordinatePairing I (pairedContractionCoordinates I z.1)
      (pairedCreationCoordinates I z.1) - z.2 ^ 2 := by
  rw [CliffordAlgebra.EquivEven.Q'_apply, pairedQuadratic_apply I z.1]
  simp [pow_two]

/-- The action of the negative coordinate Clifford algebra with one
additional coordinate. The last coordinate acts by $i$ times the
exterior grade involution. -/
def pairedAugmentedCliffordExteriorAction :
    CliffordAlgebra Q₁ →ₐ[ℂ] EndU :=
  cliffordSpinExteriorAction Q₁
    ((pairedCreationCoordinates I).comp (LinearMap.fst ℂ V ℂ))
    (((coordinatePairing I).comp (pairedContractionCoordinates I)).comp (LinearMap.fst ℂ V ℂ))
    (LinearMap.snd ℂ V ℂ) (pairedAugmentedQuadratic_apply I)

set_option backward.isDefEq.respectTransparency false in
private theorem pairedAugmentedCliffordExteriorAction_v (x : V) :
    pairedAugmentedCliffordExteriorAction I (CliffordAlgebra.EquivEven.v Q x) =
      pairedNegativeCliffordExteriorAction I (CliffordAlgebra.ι Q x) := by
  rw [pairedNegativeCliffordExteriorAction_ι]
  change pairedAugmentedCliffordExteriorAction I (CliffordAlgebra.ι Q₁ (x, 0)) = _
  rw [pairedAugmentedCliffordExteriorAction, cliffordSpinExteriorAction_ι]
  simp

set_option backward.isDefEq.respectTransparency false in
private theorem pairedAugmentedCliffordExteriorAction_e0 :
    pairedAugmentedCliffordExteriorAction I (CliffordAlgebra.EquivEven.e0 Q) =
      Complex.I • P := by
  change pairedAugmentedCliffordExteriorAction I (CliffordAlgebra.ι Q₁ (0, 1)) = _
  rw [pairedAugmentedCliffordExteriorAction, cliffordSpinExteriorAction_ι]
  simp [exteriorCreationContraction]

omit [Fintype I] [LinearOrder I] in
private theorem exteriorParity_mul_self : P * P = 1 := by
  apply LinearMap.ext
  exact CliffordAlgebra.involute_involute

private theorem exteriorImaginaryParity_sq : (Complex.I • P) * (Complex.I • P) = -1 := by
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, exteriorParity_mul_self I,
    Complex.I_mul_I, neg_one_smul]

private def exteriorParityPhase : Ue ≃ₗ[ℂ] Ue :=
  LinearEquiv.ofLinearMap (f := 1 + Complex.I • P)
    (g := (1 / 2 : ℂ) • (1 - Complex.I • P))
    (by
      change (1 + Complex.I • P) * ((1 / 2 : ℂ) • (1 - Complex.I • P)) = 1
      rw [Algebra.mul_smul_comm]
      have h : (1 + Complex.I • P) * (1 - Complex.I • P) = (2 : ℂ) • (1 : EndU) := by
        simp only [add_mul, mul_sub, one_mul, mul_one, exteriorImaginaryParity_sq I, two_smul]
        abel
      rw [h, smul_smul]
      norm_num)
    (by
      change ((1 / 2 : ℂ) • (1 - Complex.I • P)) * (1 + Complex.I • P) = 1
      rw [Algebra.smul_mul_assoc]
      have h : (1 - Complex.I • P) * (1 + Complex.I • P) = (2 : ℂ) • (1 : EndU) := by
        simp only [sub_mul, mul_add, mul_one, one_mul, exteriorImaginaryParity_sq I, two_smul]
        abel
      rw [h, smul_smul]
      norm_num)

private theorem exteriorParityPhase_conj (T : EndU) (hT : P * T = -(T * P)) :
    (exteriorParityPhase I).conjAlgEquiv ℂ T = Complex.I • (P * T) := by
  let D : EndU := 1 + Complex.I • P
  let D' : EndU := (1 / 2 : ℂ) • (1 - Complex.I • P)
  have hD : D * D' = 1 := by
    apply LinearMap.ext
    exact fun x ↦ (exteriorParityPhase I).apply_symm_apply x
  have hPP : P * T * P = -T :=
    (congrArg (fun a : EndU ↦ a * P) hT).trans
      ((neg_mul (T * P) P).trans (by rw [mul_assoc, exteriorParity_mul_self I, mul_one]))
  have hsc : (Complex.I • (P * T)) * (Complex.I • P) = T := by
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hPP,
      Complex.I_mul_I, neg_one_smul, neg_neg]
  have he : D * T = (Complex.I • (P * T)) * D := by
    change (1 + Complex.I • P) * T = (Complex.I • (P * T)) * (1 + Complex.I • P)
    rw [add_mul, one_mul, Algebra.smul_mul_assoc, mul_add, mul_one, hsc, add_comm]
  change D * T * D' = _
  rw [he, mul_assoc, hD, mul_one]

private theorem augmentedAction_comp_toEven :
    ((pairedAugmentedCliffordExteriorAction I).comp (CliffordAlgebra.even Q₁).val).comp
        (CliffordAlgebra.toEven Q) =
      ((exteriorParityPhase I).conjAlgEquiv ℂ).toAlgHom.comp
        (pairedNegativeCliffordExteriorAction I) := by
  apply CliffordAlgebra.hom_ext
  apply LinearMap.ext
  intro x
  change pairedAugmentedCliffordExteriorAction I
      (CliffordAlgebra.toEven Q (CliffordAlgebra.ι Q x) : CliffordAlgebra Q₁) =
    (exteriorParityPhase I).conjAlgEquiv ℂ
      (pairedNegativeCliffordExteriorAction I (CliffordAlgebra.ι Q x))
  rw [CliffordAlgebra.toEven_ι, map_mul, pairedAugmentedCliffordExteriorAction_e0,
    pairedAugmentedCliffordExteriorAction_v, pairedNegativeCliffordExteriorAction_ι]
  rw [exteriorParityPhase_conj I, Algebra.smul_mul_assoc]
  apply LinearMap.ext
  exact exteriorParity_creationContraction _ _

/-- In one higher dimension the even Clifford action is an algebra
isomorphism onto the endomorphism algebra of the same exterior space. -/
def pairedAugmentedEvenCliffordExteriorEquiv :
    CliffordAlgebra.even Q₁ ≃ₐ[ℂ] EndU :=
  ((CliffordAlgebra.equivEven Q).symm.trans (pairedNegativeCliffordExteriorEquiv I)).trans
    ((exteriorParityPhase I).conjAlgEquiv ℂ)

theorem pairedAugmentedEvenCliffordExteriorEquiv_apply (z : CliffordAlgebra.even Q₁) :
    pairedAugmentedEvenCliffordExteriorEquiv I z =
      pairedAugmentedCliffordExteriorAction I (z : CliffordAlgebra Q₁) := by
  obtain ⟨x, rfl⟩ := (CliffordAlgebra.equivEven Q).surjective z
  change (exteriorParityPhase I).conjAlgEquiv ℂ
      (pairedNegativeCliffordExteriorEquiv I
        ((CliffordAlgebra.equivEven Q).symm (CliffordAlgebra.equivEven Q x))) = _
  rw [AlgEquiv.symm_apply_apply, pairedNegativeCliffordExteriorEquiv_apply]
  exact (DFunLike.congr_fun (augmentedAction_comp_toEven I) x).symm

end Langlands.RealCoveringGroups
