import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpinCliffordMonomialAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpinCartanClifford
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorSignInvariants

/-! # Covariance of the ordered coordinate products in the spin normalizer -/

noncomputable section

open Langlands.ClassicalAndExceptionalGroups CliffordAlgebra Matrix Module Set
open scoped BigOperators

namespace Langlands.RealCoveringGroups

variable {J : Type*} [Fintype J] [LinearOrder J]
private local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)

variable (s : ℝ)
local notation "Q" => QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ s)
local notation "C" => CliffordAlgebra Q
local notation "b" => Pi.basisFun ℝ J
local notation "B" => cliffordOrderedBasis Q b

private theorem cliffordOrderedBasis_isUnit (hs : s ≠ 0) (I : Finset J) : IsUnit (B I) := by
  rw [cliffordOrderedBasis_apply Q b (typeDCliffordCoordinate_ortho s)]
  apply List.prod_isUnit
  intro x hx
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
  apply CliffordAlgebra.isUnit_ι_of_isUnit
  rw [typeDCliffordCoordinate_sq]
  exact isUnit_iff_ne_zero.mpr hs

/-- The increasing product of the orthonormal Clifford generators on a subset. -/
def spinCoordinateCliffordMonomial (hs : s ≠ 0) (I : Finset J) : Cˣ :=
  (cliffordOrderedBasis_isUnit s hs I).unit

@[simp] theorem spinCoordinateCliffordMonomial_val (hs : s ≠ 0) (I : Finset J) :
    (spinCoordinateCliffordMonomial s hs I : C) = B I :=
  (cliffordOrderedBasis_isUnit s hs I).unit_spec

theorem spinCoordinateCliffordMonomial_involute (hs : s ≠ 0) (I : Finset J) :
    involute (spinCoordinateCliffordMonomial s hs I : C) =
      (-1 : ℝ) ^ I.card • (spinCoordinateCliffordMonomial s hs I : C) := by
  rw [spinCoordinateCliffordMonomial_val,
    cliffordOrderedBasis_involute Q b (typeDCliffordCoordinate_ortho s)]

/-- In odd degree the last coordinate generator gives an identification
with the spin action of the opposite chirality. -/
def spinDegreeCorrectionUnit (hs : s ≠ 0) (j : J) (k : ℕ) : Cˣ :=
  if Even k then 1 else spinCoordinateCliffordMonomial s hs {j}

theorem spinDegreeCorrectionUnit_involute (hs : s ≠ 0) (j : J) (k : ℕ) :
    involute (spinDegreeCorrectionUnit s hs j k : C) =
      (-1 : ℝ) ^ k • (spinDegreeCorrectionUnit s hs j k : C) := by
  by_cases hk : Even k
  · simp [spinDegreeCorrectionUnit, hk, hk.neg_one_pow]
  · have ho := Nat.not_even_iff_odd.mp hk
    rw [spinDegreeCorrectionUnit, if_neg hk, spinCoordinateCliffordMonomial_involute,
      Finset.card_singleton, ho.neg_one_pow, pow_one]

theorem spinDegreeSign_sq (k : ℕ) : ((-1 : ℝ) ^ k) * ((-1 : ℝ) ^ k) = 1 := by
  rw [← mul_pow]
  norm_num

private def spinCoordinateIsometry (g : spinGroup Q) : Q →qᵢ Q where
  toLinearMap := spinVectorAction Q g
  map_app' v := spinVectorAction_preserves Q g v

omit [LinearOrder J] in
private theorem spinCoordinateIsometry_map_word (g : spinGroup Q) (l : List (J → ℝ)) :
    CliffordAlgebra.map (spinCoordinateIsometry s g) (l.map (CliffordAlgebra.ι Q)).prod =
      (g : C) * (l.map (CliffordAlgebra.ι Q)).prod * (g⁻¹ : spinGroup Q) := by
  let u := spinGroup.toUnits g
  change _ = (u : C) * (l.map (CliffordAlgebra.ι Q)).prod * (↑(u⁻¹) : C)
  induction l with
  | nil => simp
  | cons v l ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, ih, CliffordAlgebra.map_apply_ι]
    have h := ι_spinVectorAction Q g v
    change CliffordAlgebra.ι Q (spinCoordinateIsometry s g v) =
      (u : C) * CliffordAlgebra.ι Q v * (↑(u⁻¹) : C) at h
    rw [h]
    simp only [mul_assoc, Units.inv_mul_cancel_left]

set_option backward.isDefEq.respectTransparency false in
/-- A common permutation gives the same reordering sign in the real
Clifford monomial and in the complex exterior basis vector. -/
theorem spinCoordinateClifford_signedColumns (hs : s ≠ 0) (g : spinGroup Q)
    (π : Equiv.Perm J) (d : J → ℤˣ) (k : ℕ) (I : powersetCard J k)
    (hd : ∀ j, (spinVectorAction Q g : Module.End ℝ (J → ℝ)) (b j) =
      ((d j : ℤ) : ℝ) • b (π j)) :
    ∃ ε : ℤˣ,
      (∀ (a : J → ℂ) (A : Module.End ℂ (J → ℂ)),
        (∀ j, A (Pi.basisFun ℂ J j) = a j • Pi.basisFun ℂ J (π j)) →
        exteriorPower.map k A (Basis.exteriorPower k (Pi.basisFun ℂ J) I) =
          ((∏ j ∈ I.val, a j) * ((ε : ℤ) : ℂ)) •
            Basis.exteriorPower k (Pi.basisFun ℂ J) (powersetCard.map k π.toEmbedding I)) ∧
      (g : C) * (spinCoordinateCliffordMonomial s hs I.val : C) =
        ((∏ j ∈ I.val, ((d j : ℤ) : ℝ)) * ((ε : ℤ) : ℝ)) •
          ((spinCoordinateCliffordMonomial s hs (I.val.map π.toEmbedding) : C) * (g : C)) := by
  obtain ⟨ε, hε⟩ := exteriorPower_monomial_basis_uniformSign k π I
  refine ⟨ε, hε ℂ, ?_⟩
  let f := spinCoordinateIsometry s g
  let I' := powersetCard.map k π.toEmbedding I
  let U := exteriorPowerToClifford Q k
  let e := (b).exteriorPower k
  let m (j : J) : ℝ := ((d j : ℤ) : ℝ)
  let c := (∏ j ∈ I.val, m j) * ((ε : ℤ) : ℝ)
  have h₁ : U (exteriorPower.map k f.toLinearMap (e I)) = U (c • e I') :=
    congrArg U (hε ℝ m f.toLinearMap hd)
  have h₂ : U (exteriorPower.map k f.toLinearMap (e I)) =
      CliffordAlgebra.map f (B I.val) := by
    rw [cliffordOrderedBasis_eq_exterior Q b I]
    exact LinearMap.congr_fun (exteriorPowerToClifford_intertwines Q b
      (typeDCliffordCoordinate_ortho s) k f) (e I)
  have h₃ : CliffordAlgebra.map f (B I.val) = (g : C) * B I.val * (g⁻¹ : spinGroup Q) := by
    let v (i : Fin I.val.card) :=
      b (powersetCard.orderIsoOfFin (powersetCard.ofCard (s := I.val) rfl) i)
    simpa only [f, v, cliffordOrderedBasis_apply Q b (typeDCliffordCoordinate_ortho s),
      List.map_ofFn, Function.comp_def] using spinCoordinateIsometry_map_word s g (List.ofFn v)
  have h₄ : (g : C) * B I.val * (g⁻¹ : spinGroup Q) = c • B I'.val := by
    rw [← h₃, ← h₂, h₁, map_smul, cliffordOrderedBasis_eq_exterior Q b I']
  have hh := congrArg (· * (g : C)) h₄
  have hgg : (g⁻¹ : spinGroup Q) * g = 1 := inv_mul_cancel g
  have hgg' : ((g⁻¹ : spinGroup Q) : C) * (g : C) = 1 := congrArg Subtype.val hgg
  have hI' : I'.val = I.val.map π.toEmbedding := rfl
  simpa only [c, m, hI', mul_assoc, hgg', mul_one, smul_mul_assoc, spinCoordinateCliffordMonomial_val]
    using hh

end Langlands.RealCoveringGroups
