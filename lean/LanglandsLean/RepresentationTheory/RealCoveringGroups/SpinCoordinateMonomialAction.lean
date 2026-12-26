import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.RepresentationTheory.Basic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpinCartanClifford

/-! # Covariance of the ordered coordinate products in the spin normalizer -/

noncomputable section

namespace Langlands.RealCoveringGroups

section
open CliffordAlgebra Module Representation
variable {E V : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup V]
  [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

variable {Q : QuadraticForm ℝ E}
local notation "C" => CliffordAlgebra Q
local notation "C₀" => CliffordAlgebra.even Q

private theorem clifford_mem_even_of_involute_eq (x : C) (h : involute x = x) : x ∈ C₀ := by
  change x ∈ evenOdd Q 0
  have hh : x ∈ evenOdd Q 0 ⊔ evenOdd Q 1 := by
    rw [(evenOdd_isCompl Q).sup_eq_top]
    trivial
  obtain ⟨x₀, hx₀, x₁, hx₁, rfl⟩ := Submodule.mem_sup.mp hh
  have he : x₀ + -x₁ = x₀ + x₁ := by
    simpa only [map_add, involute_eq_of_mem_even hx₀, involute_eq_of_mem_odd hx₁] using h
  have hz : (2 : ℝ) • x₁ = 0 := by
    rw [two_smul]
    calc
      x₁ + x₁ = x₁ + -x₁ := congrArg (x₁ + ·) (add_left_cancel he).symm
      _ = 0 := add_neg_cancel x₁
  rw [(smul_eq_zero.mp hz).resolve_left (by norm_num), add_zero]
  exact hx₀

private theorem involute_coe_inv {u : Cˣ} {a : ℝ} (ha : a * a = 1)
    (hu : involute (u : C) = a • (u : C)) :
    involute (↑(u⁻¹) : C) = a • (↑(u⁻¹) : C) := by
  have h : involute (↑(u⁻¹) : C) * (u : C) = (a • (↑(u⁻¹) : C)) * (u : C) := by
    calc
      _ = (a * a) • (involute (↑(u⁻¹) : C) * (u : C)) := by rw [ha, one_smul]
      _ = a • (involute (↑(u⁻¹) : C) * involute (u : C)) := by
        rw [hu, mul_smul_comm, smul_smul]
      _ = a • (1 : C) := by rw [← map_mul, Units.inv_mul, map_one]
      _ = _ := by rw [smul_mul_assoc, Units.inv_mul]
  have he := congrArg (· * (↑(u⁻¹) : C)) h
  simpa only [mul_assoc, Units.mul_inv, mul_one] using he

private def evenCliffordOfFixed (x : C) (hx : involute x = x) : C₀ :=
  ⟨x, clifford_mem_even_of_involute_eq x hx⟩

private theorem involute_conjugate_eq (u : Cˣ) (a : ℝ) (ha : a * a = 1)
    (hu : involute (u : C) = a • (u : C)) (x : C₀) :
    involute ((↑(u⁻¹) : C) * x.val * (u : C)) = (↑(u⁻¹) : C) * x.val * (u : C) := by
  rw [map_mul, map_mul, involute_coe_inv ha hu, involute_eq_of_mem_even x.property, hu,
    smul_mul_assoc, smul_mul_smul_comm, ha, one_smul]

/-- Conjugation by a homogeneous Clifford unit preserves the even algebra. -/
def evenCliffordConjugation (u : Cˣ) (a : ℝ) (ha : a * a = 1)
    (hu : involute (u : C) = a • (u : C)) : C₀ →ₐ[ℝ] C₀ where
  toFun x := evenCliffordOfFixed _ (involute_conjugate_eq u a ha hu x)
  map_one' := Subtype.ext (by change (↑(u⁻¹) : C) * 1 * (u : C) = 1; simp)
  map_mul' x y := Subtype.ext (by
    change (↑(u⁻¹) : C) * (x.val * y.val) * (u : C) =
      ((↑(u⁻¹) : C) * x.val * (u : C)) * ((↑(u⁻¹) : C) * y.val * (u : C))
    simp only [mul_assoc, Units.mul_inv_cancel_left])
  map_zero' := Subtype.ext (by change (↑(u⁻¹) : C) * 0 * (u : C) = 0; simp)
  map_add' x y := Subtype.ext (by
    change (↑(u⁻¹) : C) * (x.val + y.val) * (u : C) = _
    rw [mul_add, add_mul]; rfl)
  commutes' r := Subtype.ext (by
    change (↑(u⁻¹) : C) * algebraMap ℝ C r * (u : C) = algebraMap ℝ C r
    rw [← Algebra.commutes r (↑(u⁻¹) : C), mul_assoc, Units.inv_mul, mul_one])

@[simp] theorem evenCliffordConjugation_val (u : Cˣ) (a : ℝ) (ha : a * a = 1)
    (hu : involute (u : C) = a • (u : C)) (x : C₀) :
    (evenCliffordConjugation u a ha hu x).val = (↑(u⁻¹) : C) * x.val * (u : C) := rfl

/-- The product of a homogeneous unit inverse and a unit of the same
parity is a unit in the even Clifford algebra. -/
def evenCliffordRelativeUnit (u v : Cˣ) (a : ℝ) (ha : a * a = 1)
    (hu : involute (u : C) = a • (u : C)) (hv : involute (v : C) = a • (v : C)) : C₀ˣ where
  val := evenCliffordOfFixed ((↑(u⁻¹) : C) * (v : C)) (by
    rw [map_mul, involute_coe_inv ha hu, hv, smul_mul_smul_comm, ha, one_smul])
  inv := evenCliffordOfFixed ((↑(v⁻¹) : C) * (u : C)) (by
    rw [map_mul, involute_coe_inv ha hv, hu, smul_mul_smul_comm, ha, one_smul])
  val_inv := Subtype.ext (by
    change ((↑(u⁻¹) : C) * (v : C)) * ((↑(v⁻¹) : C) * (u : C)) = 1
    simp [mul_assoc])
  inv_val := Subtype.ext (by
    change ((↑(v⁻¹) : C) * (u : C)) * ((↑(u⁻¹) : C) * (v : C)) = 1
    simp [mul_assoc])

/-- The action of the actual spin group induced by an even Clifford action. -/
def evenCliffordSpinInclusion : spinGroup Q →* C₀ where
  toFun x := ⟨x.val, spinGroup.mem_even x.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

variable (ρ : CliffordAlgebra.even Q →ₐ[ℝ] Module.End ℂ V)
  (u : (CliffordAlgebra Q)ˣ) (a : ℝ) (ha : a * a = 1)
  (hu : involute (u : CliffordAlgebra Q) = a • (u : CliffordAlgebra Q))

/-- The spin action conjugated by a unit of the parity of the exterior degree. -/
def cliffordConjugatedSpinRepresentation : Representation ℂ (spinGroup Q) V :=
  ρ.toMonoidHom.comp ((evenCliffordConjugation u a ha hu).toMonoidHom.comp evenCliffordSpinInclusion)

/-- The relative even product acts by an invertible map from the original
spin action to the space of its conjugated spin action. -/
def cliffordMonomialSpinMap (v : Cˣ) (hv : involute (v : C) = a • (v : C)) : V ≃ₗ[ℂ] V :=
  LinearMap.GeneralLinearGroup.toLinearEquiv
    (Units.map ρ.toMonoidHom (evenCliffordRelativeUnit u v a ha hu hv))

set_option backward.isDefEq.respectTransparency false in
/-- Conjugation of the ordered Clifford products gives the covariance of
the maps between the spin actions. -/
theorem cliffordMonomialSpinMap_covariance (g : spinGroup Q)
    (v w : Cˣ) (hv : involute (v : C) = a • (v : C))
    (hw : involute (w : C) = a • (w : C)) (c : ℝ)
    (h : (g : C) * (v : C) = c • ((w : C) * (g : C))) (x : V) :
    cliffordConjugatedSpinRepresentation ρ u a ha hu g
      (cliffordMonomialSpinMap ρ u a ha hu v hv x) =
      c • cliffordMonomialSpinMap ρ u a ha hu w hw
        (ρ (evenCliffordSpinInclusion g) x) := by
  let g₀ := evenCliffordSpinInclusion g
  let U := evenCliffordConjugation u a ha hu g₀
  let V₀ := (evenCliffordRelativeUnit u v a ha hu hv).val
  let W := (evenCliffordRelativeUnit u w a ha hu hw).val
  have hmul : U * V₀ = c • (W * g₀) := by
    apply Subtype.ext
    change ((↑(u⁻¹) : C) * (g : C) * (u : C)) * ((↑(u⁻¹) : C) * (v : C)) =
      c • (((↑(u⁻¹) : C) * (w : C)) * (g : C))
    calc
      _ = (↑(u⁻¹) : C) * ((g : C) * (v : C)) := by
        simp only [mul_assoc, Units.mul_inv_cancel_left]
      _ = _ := by rw [h, mul_smul_comm, ← mul_assoc]
  change ρ U (ρ V₀ x) = c • ρ W (ρ g₀ x)
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, hmul, map_smul]
  rfl
end
open Langlands.ClassicalAndExceptionalGroups CliffordAlgebra Matrix Module Set
open scoped BigOperators
variable {J : Type*} [Fintype J] [LinearOrder J]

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
