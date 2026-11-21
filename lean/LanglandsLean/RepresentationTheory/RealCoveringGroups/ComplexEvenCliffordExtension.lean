import LanglandsLean.RepresentationTheory.RealCoveringGroups.CliffordVolumeDegrees
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorCliffordGrading
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealSpinCliffordAction

/-! The even Clifford action of a real coordinate spin group extends
uniquely from real to complex Clifford coefficients. -/

noncomputable section

open CliffordAlgebra Module Set
open scoped BigOperators

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

section AlgebraExtension

variable {I A B D : Type*} [Fintype I]
  [Ring A] [Algebra ℝ A]
  [Ring B] [Algebra ℝ B] [Algebra ℂ B] [IsScalarTower ℝ ℂ B]
  [Ring D] [Algebra ℝ D] [Algebra ℂ D] [IsScalarTower ℝ ℂ D]

set_option backward.isDefEq.respectTransparency false in
/-- If a real algebra basis maps to a complex basis, each real
algebra action on a complex algebra extends uniquely by complex linearity. -/
theorem existsUnique_complexAlgHom_of_basis
    (i : A →ₐ[ℝ] B) (e : Basis I ℝ A) (b : Basis I ℂ B)
    (hb : ∀ j, i (e j) = b j) (F : A →ₐ[ℝ] D) :
    ∃! G : B →ₐ[ℂ] D, ∀ x, G (i x) = F x := by
  letI : Module ℝ B := Algebra.toModule
  letI : Module ℝ D := Algebra.toModule
  let l : B →ₗ[ℂ] D := b.constr ℂ (fun j ↦ F (e j))
  let lR : B →ₗ[ℝ] D := l.restrictScalars ℝ
  have hl (x : A) : l (i x) = F x := by
    have he : lR.comp i.toLinearMap = F.toLinearMap := by
      apply e.ext
      intro j
      change l (i (e j)) = F (e j)
      rw [hb]
      exact b.constr_basis ℂ _ _
    exact DFunLike.congr_fun he x
  have hunit : l 1 = 1 := by simpa only [map_one] using hl 1
  have hm (j s : I) : l (b j * b s) = l (b j) * l (b s) := by
    calc
      l (b j * b s) = l (i (e j * e s)) := congrArg l
        ((congrArg₂ (· * ·) (hb j).symm (hb s).symm).trans (i.map_mul (e j) (e s)).symm)
      _ = F (e j * e s) := hl _
      _ = F (e j) * F (e s) := F.map_mul _ _
      _ = l (b j) * l (b s) := congrArg₂ (· * ·)
        ((hl (e j)).symm.trans (congrArg l (hb j)))
        ((hl (e s)).symm.trans (congrArg l (hb s)))
  have hleft (j : I) (y : B) : l (b j * y) = l (b j) * l y := by
    rw [← b.sum_repr y]
    simp only [Finset.mul_sum, Algebra.mul_smul_comm, map_sum, map_smul, hm]
  let G : B →ₐ[ℂ] D :=
    { toFun := l
      map_one' := hunit
      map_zero' := l.map_zero
      map_add' := l.map_add
      map_mul' := fun x y ↦ by
        rw [← b.sum_repr x]
        simp only [Finset.sum_mul, Algebra.smul_mul_assoc, map_sum, map_smul, hleft]
      commutes' := fun z ↦ by
        simp only [Algebra.algebraMap_eq_smul_one, map_smul, hunit] }
  refine ⟨G, hl, fun H hH ↦ ?_⟩
  have he : H.toLinearMap = G.toLinearMap := by
    apply b.ext
    intro j
    change H (b j) = G (b j)
    rw [← hb, hH, show G (i (e j)) = F (e j) from hl _]
  exact AlgHom.ext (fun x ↦ DFunLike.congr_fun he x)

end AlgebraExtension

section CoordinateEvenBasis

private local instance : Invertible (2 : ℂ) := invertibleOfNonzero (by norm_num)

variable {J V : Type*} [Fintype J] [LinearOrder J] [AddCommGroup V] [Module ℂ V]
  (Q : QuadraticForm ℂ V) (b : Basis J ℂ V)
  (hb : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j))

local notation "F" => {s : Finset J // Even s.card}

include hb in
private theorem complexCliffordOrderedBasis_as_orderedProduct (s : Finset J) :
    complexCliffordOrderedBasis Q b s =
      (List.ofFn fun i : Fin s.card ↦ CliffordAlgebra.ι Q
        (b (powersetCard.orderIsoOfFin (powersetCard.ofCard (s := s) rfl) i))).prod := by
  let T : powersetCard J s.card := powersetCard.ofCard rfl
  let e := powersetCard.orderIsoOfFin T
  change complexCliffordOrderedBasis Q b T.val =
    (List.ofFn fun i : Fin s.card ↦ CliffordAlgebra.ι Q (b (e i))).prod
  rw [← exteriorPowerToClifford_coordinateBasis Q b s.card T, exteriorPower.basis_apply,
    exteriorPower.ιMulti_family]
  exact exteriorPowerToClifford_ιMulti Q _ (fun i j h ↦
    hb _ _ (fun he ↦ h (e.injective (Subtype.ext he))))

set_option backward.isDefEq.respectTransparency false in
/-- The ordered monomials of even degree form a complex basis of the
even Clifford algebra. -/
def complexCliffordOrderedEvenBasis : Basis F ℂ (CliffordAlgebra.even Q) := by
  classical
  let B := complexCliffordOrderedBasis Q b
  let v (s : F) : CliffordAlgebra.even Q :=
    ⟨B s.val, (cliffordInvolute_eq_self_iff_mem_even Q _).mp (by
      rw [complexCliffordOrderedBasis_involute Q b hb, s.property.neg_one_pow, one_smul])⟩
  let j : CliffordAlgebra.even Q →ₗ[ℂ] CliffordAlgebra Q :=
    (CliffordAlgebra.even Q).val.toLinearMap
  have hli : LinearIndependent ℂ v := by
    apply LinearIndependent.of_comp j
    change LinearIndependent ℂ (B ∘ fun s : F ↦ s.val)
    exact B.linearIndependent.comp _ Subtype.val_injective
  refine Basis.mk hli ?_
  intro x _
  have hx := CliffordAlgebra.involute_eq_of_mem_even x.property
  have hcoord (s : Finset J) :
      (B.coord s).comp (CliffordAlgebra.involute (Q := Q)).toLinearMap =
        (-1 : ℂ) ^ s.card • B.coord s := by
    apply B.ext
    intro t
    change B.coord s (CliffordAlgebra.involute (B t)) =
      (-1 : ℂ)^s.card • B.coord s (B t)
    rw [complexCliffordOrderedBasis_involute Q b hb, map_smul]
    change (-1 : ℂ)^t.card • B.coord s (B t) = (-1 : ℂ)^s.card • B.coord s (B t)
    by_cases h : t = s
    · subst t
      rfl
    · simp [Basis.coord_apply, h, Ne.symm h]
  have hzero (s : Finset J) (hs : ¬ Even s.card) : B.coord s x.val = 0 := by
    have he := DFunLike.congr_fun (hcoord s) x.val
    change B.coord s (CliffordAlgebra.involute x.val) =
      (-1 : ℂ)^s.card * B.coord s x.val at he
    rw [hx, (Nat.not_even_iff_odd.mp hs).neg_one_pow, neg_one_mul] at he
    exact CharZero.neg_eq_self_iff.mp he.symm
  let u (s : Finset J) : CliffordAlgebra.even Q :=
    if hs : Even s.card then B.coord s x.val • v ⟨s, hs⟩ else 0
  have hsum : (∑ s, u s) = x := by
    apply Subtype.ext
    change j (∑ s, u s) = x.val
    calc
      _ = ∑ s, B.coord s x.val • B s := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        by_cases hs : Even s.card
        · simp only [u, dif_pos hs, map_smul]
          rfl
        · simp only [u, dif_neg hs, map_zero, hzero s hs, zero_smul]
      _ = x.val := B.sum_repr x.val
  rw [← hsum]
  refine Submodule.sum_mem _ fun s _ ↦ ?_
  by_cases hs : Even s.card
  · simp only [u, dif_pos hs]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩)
  · simp [u, hs]

@[simp] theorem complexCliffordOrderedEvenBasis_val (s : F) :
    (complexCliffordOrderedEvenBasis Q b hb s).val = complexCliffordOrderedBasis Q b s.val := by
  unfold complexCliffordOrderedEvenBasis
  rw [Basis.mk_apply]

end CoordinateEvenBasis

section CliffordExtension

variable {J : Type*} [Fintype J] [LinearOrder J] (w : J → ℝ)

local notation "Qℝ" => QuadraticMap.weightedSumSquares ℝ w
local notation "Qℂ" => QuadraticMap.weightedSumSquares ℂ (fun j ↦ (w j : ℂ))
local notation "bℝ" => Pi.basisFun ℝ J
local notation "bℂ" => Pi.basisFun ℂ J

private local instance : Algebra ℝ (CliffordAlgebra.even Qℂ) := Algebra.compHom _ Complex.ofRealHom
private local instance : IsScalarTower ℝ ℂ (CliffordAlgebra.even Qℂ) :=
  IsScalarTower.of_algebraMap_eq' rfl

private theorem complexifyCoordinateClifford_coordinate (i : J) :
    complexifyCoordinateClifford w (CliffordAlgebra.ι Qℝ (bℝ i)) =
      CliffordAlgebra.ι Qℂ (bℂ i) := by
  rw [complexifyCoordinateClifford_ι]
  congr 1
  funext j
  change ((bℝ i j : ℝ) : ℂ) = bℂ i j
  by_cases h : j = i <;> simp [Pi.basisFun_apply, Pi.single_apply, h]

/-- The coordinate scalar extension, restricted to the even algebras. -/
def complexifyCoordinateEvenClifford :
    CliffordAlgebra.even Qℝ →ₐ[ℝ] CliffordAlgebra.even Qℂ :=
  { toFun := fun x ↦ ⟨complexifyCoordinateClifford w x.val,
      complexifyCoordinateClifford_mem_even w x.val x.property⟩
    map_one' := Subtype.ext (map_one _)
    map_zero' := Subtype.ext (map_zero _)
    map_mul' := fun x y ↦ Subtype.ext (map_mul (complexifyCoordinateClifford w) x.val y.val)
    map_add' := fun x y ↦ Subtype.ext (map_add (complexifyCoordinateClifford w) x.val y.val)
    commutes' := fun t ↦ Subtype.ext ((complexifyCoordinateClifford w).commutes t) }

set_option backward.isDefEq.respectTransparency false in
/-- Scalar extension carries the real ordered monomials to the corresponding
complex ordered monomials, with the same coordinate ordering. -/
theorem complexifyCoordinateEvenClifford_basis
    (hℝ : ∀ i j, i ≠ j → (Qℝ).IsOrtho (bℝ i) (bℝ j))
    (hℂ : ∀ i j, i ≠ j → (Qℂ).IsOrtho (bℂ i) (bℂ j))
    (s : {s : Finset J // Even s.card}) :
    complexifyCoordinateEvenClifford w (cliffordOrderedEvenBasis Qℝ bℝ hℝ s) =
      complexCliffordOrderedEvenBasis Qℂ bℂ hℂ s := by
  apply Subtype.ext
  change complexifyCoordinateClifford w (cliffordOrderedEvenBasis Qℝ bℝ hℝ s).val =
    (complexCliffordOrderedEvenBasis Qℂ bℂ hℂ s).val
  rw [cliffordOrderedEvenBasis_val, complexCliffordOrderedEvenBasis_val,
    cliffordOrderedBasis_apply Qℝ bℝ hℝ,
    complexCliffordOrderedBasis_as_orderedProduct Qℂ bℂ hℂ]
  simp only [map_list_prod, List.map_ofFn, Function.comp_def,
    complexifyCoordinateClifford_coordinate]

/-- A real even Clifford action on a complex vector space extends
uniquely to a complex even Clifford action. -/
theorem existsUnique_complexEvenCliffordAction_of_coordinateAction
    (hℝ : ∀ i j, i ≠ j → (Qℝ).IsOrtho (bℝ i) (bℝ j))
    (hℂ : ∀ i j, i ≠ j → (Qℂ).IsOrtho (bℂ i) (bℂ j))
    {X : Type*} [AddCommGroup X] [Module ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X]
    (F : CliffordAlgebra.even Qℝ →ₐ[ℝ] Module.End ℂ X) :
    ∃! G : CliffordAlgebra.even Qℂ →ₐ[ℂ] Module.End ℂ X,
      ∀ x, G (complexifyCoordinateEvenClifford w x) = F x := by
  exact existsUnique_complexAlgHom_of_basis (complexifyCoordinateEvenClifford w)
    (cliffordOrderedEvenBasis Qℝ bℝ hℝ) (complexCliffordOrderedEvenBasis Qℂ bℂ hℂ)
    (complexifyCoordinateEvenClifford_basis w hℝ hℂ) F

private local instance {X : Type*} [AddCommGroup X] [Module ℂ X] : Algebra ℝ (Module.End ℂ X) :=
  Algebra.compHom _ Complex.ofRealHom

private local instance {X : Type*} [AddCommGroup X] [Module ℂ X] :
    IsScalarTower ℝ ℂ (Module.End ℂ X) := IsScalarTower.of_algebraMap_eq' rfl

/-- Restriction from the complex even algebra gives exactly the original
real even Clifford action on the spin subgroup. -/
theorem realSpinRepresentationOfClifford_apply_of_realExtension
    {X : Type*} [AddCommGroup X] [Module ℂ X]
    (F : CliffordAlgebra.even Qℝ →ₐ[ℝ] Module.End ℂ X)
    (G : CliffordAlgebra.even Qℂ →ₐ[ℂ] Module.End ℂ X)
    (hG : ∀ x, G (complexifyCoordinateEvenClifford w x) = F x) (g : spinGroup Qℝ) :
    realSpinRepresentationOfClifford w G g = F ⟨g.val, spinGroup.mem_even g.property⟩ :=
  hG ⟨g.val, spinGroup.mem_even g.property⟩

end CliffordExtension

end Langlands.RealCoveringGroups

