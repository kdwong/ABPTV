import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpinCartanEvenClifford
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CliffordExteriorMonomials
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalHodgeOperator

/-! # The Clifford volume and complementary exterior degrees

In an orthonormal basis for the negative form, the Clifford square
of a degree-$m$ coordinate monomial is $(-1)^{m(m+1)/2}$.
The product of complementary monomials is their exterior sign
times the volume. Hence right multiplication by the volume
exchanges complementary degrees and restricts, up to a common
scalar, to the standard Hodge operator in middle degree.
-/

noncomputable section

open CliffordAlgebra Module Set LinearMap
open scoped BigOperators

namespace Langlands.RealCoveringGroups

open Langlands.ClassicalAndExceptionalGroups

private local instance : Invertible (2 : ℂ) := invertibleOfNonzero (by norm_num)

variable {I V : Type*} [Fintype I] [LinearOrder I] [AddCommGroup V] [Module ℂ V]
  (Q : QuadraticForm ℂ V) (b : Basis I ℂ V)

local notation "E" => ExteriorAlgebra ℂ V
local notation "Cl" => CliffordAlgebra Q

private theorem formComparisonProof :
    Q.associated.toQuadraticMap = Q - 0 := by
  rw [sub_zero]
  exact QuadraticMap.toQuadraticMap_associated ℂ Q

/-- The Clifford basis obtained from the exterior basis of an ordered
orthogonal basis. -/
def complexCliffordOrderedBasis : Basis (Finset I) ℂ Cl :=
  b.ExteriorAlgebra.map (CliffordAlgebra.changeFormEquiv (formComparisonProof Q))

private def subsetOrderList (s : Finset I) : List I :=
  List.ofFn fun i : Fin s.card ↦ (s.orderIsoOfFin rfl i : I)

omit [Fintype I] in
private theorem subsetOrderList_mem (s : Finset I) (i : I) :
    i ∈ subsetOrderList s ↔ i ∈ s := by
  simp only [subsetOrderList, List.mem_ofFn]
  constructor
  · rintro ⟨k, rfl⟩
    exact (s.orderIsoOfFin rfl k).property
  · intro hi
    obtain ⟨k, hk⟩ := (s.orderIsoOfFin rfl).surjective ⟨i, hi⟩
    exact ⟨k, congrArg Subtype.val hk⟩

omit [Fintype I] in
private theorem subsetOrderList_nodup (s : Finset I) : (subsetOrderList s).Nodup :=
  List.nodup_ofFn_ofInjective (fun _ _ h ↦ (s.orderIsoOfFin rfl).injective (Subtype.ext h))

omit [Fintype I] in
private theorem subsetOrderList_length (s : Finset I) :
    (subsetOrderList s).length = s.card := List.length_ofFn

omit [Fintype I] in
private theorem exteriorBasis_as_list (s : Finset I) :
    b.ExteriorAlgebra s = ((subsetOrderList s).map (fun i ↦ ExteriorAlgebra.ι ℂ (b i))).prod := by
  rw [ExteriorAlgebra.basis_apply_ofCard b (s := s) (n := s.card) rfl]
  change ExteriorAlgebra.ιMulti ℂ s.card (fun i ↦ b (s.orderIsoOfFin rfl i : I)) = _
  rw [ExteriorAlgebra.ιMulti_apply]
  simp only [subsetOrderList, List.map_ofFn]
  rfl

omit [Fintype I] [LinearOrder I] in
private theorem changeForm_coordinateProd (horth : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j))
    (l : List I) (hn : l.Nodup) :
    CliffordAlgebra.changeFormEquiv (formComparisonProof Q)
        (l.map (fun i ↦ ExteriorAlgebra.ι ℂ (b i))).prod =
      (l.map (fun i ↦ CliffordAlgebra.ι Q (b i))).prod := by
  have h : (l.map b).Pairwise Q.IsOrtho :=
    List.pairwise_map.mpr (hn.imp (fun h ↦ horth _ _ h))
  change CliffordAlgebra.changeFormEquiv (formComparisonProof Q)
      (l.map ((ExteriorAlgebra.ι ℂ : V → E) ∘ b)).prod =
    (l.map ((CliffordAlgebra.ι Q : V → Cl) ∘ b)).prod
  rw [← List.map_map, ← List.map_map]
  exact exteriorToClifford_orthogonal_prod Q (l.map b) h

omit [Fintype I] in
private theorem cliffordBasis_as_list (horth : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j))
    (s : Finset I) :
    complexCliffordOrderedBasis Q b s =
      ((subsetOrderList s).map (fun i ↦ CliffordAlgebra.ι Q (b i))).prod := by
  rw [complexCliffordOrderedBasis, Basis.map_apply, exteriorBasis_as_list]
  exact changeForm_coordinateProd Q b horth _ (subsetOrderList_nodup s)

omit [Fintype I] in
/-- The ordered Clifford basis in any exterior degree agrees with the
canonical map from the corresponding exterior power. -/
theorem exteriorPowerToClifford_coordinateBasis (m : ℕ) (s : powersetCard I m) :
    exteriorPowerToClifford Q m (b.exteriorPower m s) = complexCliffordOrderedBasis Q b s.val := by
  rw [complexCliffordOrderedBasis, Basis.map_apply, ExteriorAlgebra.basis_eq_coe_basis b s]
  rfl

/-- The exponent in the square of an ordered Clifford monomial for
an orthonormal basis of the negative form. -/
def cliffordMonomialSquareExponent (m : ℕ) : ℕ :=
  ∑ j ∈ Finset.range m, (j + 1)

private theorem cliffordMonomialSquareExponent_succ (m : ℕ) :
    cliffordMonomialSquareExponent (m + 1) =
      cliffordMonomialSquareExponent m + (m + 1) :=
  Finset.sum_range_succ _ _

omit [Fintype I] [LinearOrder I] in
private theorem cliffordMonomial_mul_self
    (horth : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j)) (hnorm : ∀ i, Q (b i) = -1)
    (l : List I) (hn : l.Nodup) :
    let p (t : List I) := (t.map (fun i ↦ CliffordAlgebra.ι Q (b i))).prod
    p l * p l = (-1 : ℂ) ^ cliffordMonomialSquareExponent l.length • (1 : Cl) := by
  intro p
  induction l with
  | nil => simp [p, cliffordMonomialSquareExponent]
  | cons i l ih =>
    obtain ⟨hi, hn⟩ := List.nodup_cons.mp hn
    let x := CliffordAlgebra.ι Q (b i)
    let y := p l
    have hx : x * x = -1 := by
      change CliffordAlgebra.ι Q (b i) * CliffordAlgebra.ι Q (b i) = _
      rw [CliffordAlgebra.ι_sq_scalar, hnorm, map_neg, map_one]
    have hxy : x * y = (-1 : ℂ) ^ l.length • (y * x) :=
      cliffordCoordinate_mul_prod_of_notMem Q b horth i l hi
    have hyx : y * x = (-1 : ℂ) ^ l.length • (x * y) := by
      rw [hxy, smul_smul, ← mul_pow]
      norm_num
    change (x * y) * (x * y) =
      (-1 : ℂ) ^ cliffordMonomialSquareExponent (l.length + 1) • (1 : Cl)
    calc
      (x * y) * (x * y) = (x * (y * x)) * y := by simp only [mul_assoc]
      _ = (-1 : ℂ) ^ l.length • ((x * x) * (y * y)) := by
        rw [hyx, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
        simp only [mul_assoc]
      _ = _ := by
        rw [hx, show y * y = _ from ih hn, neg_one_mul, ← neg_smul, smul_smul,
          cliffordMonomialSquareExponent_succ, pow_add, pow_succ (-1 : ℂ) l.length]
        congr 1
        ring

omit [Fintype I] in
/-- A degree-$m$ ordered monomial for the negative orthonormal basis
has the sign $(-1)^{m(m+1)/2}$ as its square. -/
theorem complexCliffordOrderedBasis_sq
    (horth : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j)) (hnorm : ∀ i, Q (b i) = -1)
    (s : Finset I) :
    complexCliffordOrderedBasis Q b s * complexCliffordOrderedBasis Q b s =
      (-1 : ℂ) ^ cliffordMonomialSquareExponent s.card • (1 : Cl) := by
  rw [cliffordBasis_as_list Q b horth]
  simpa only [subsetOrderList_length] using
    cliffordMonomial_mul_self Q b horth hnorm (subsetOrderList s) (subsetOrderList_nodup s)

omit [Fintype I] in
/-- The grade involution on a coordinate monomial acts by its degree
parity. -/
theorem complexCliffordOrderedBasis_involute
    (horth : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j)) (s : Finset I) :
    CliffordAlgebra.involute (complexCliffordOrderedBasis Q b s) =
      (-1 : ℂ) ^ s.card • complexCliffordOrderedBasis Q b s := by
  rw [cliffordBasis_as_list Q b horth]
  change CliffordAlgebra.involute ((subsetOrderList s).map ((CliffordAlgebra.ι Q : V → Cl) ∘ b)).prod =
    (-1 : ℂ) ^ s.card • ((subsetOrderList s).map ((CliffordAlgebra.ι Q : V → Cl) ∘ b)).prod
  rw [← List.map_map]
  simpa only [List.length_map, subsetOrderList_length] using
    involute_clifford_vector_product Q ((subsetOrderList s).map b)

/-- The exterior sign of a subset followed by its complement, in the
ordered top exterior monomial. -/
def exteriorComplementSign (s : Finset I) : ℂ :=
  b.ExteriorAlgebra.coord Finset.univ (b.ExteriorAlgebra s * b.ExteriorAlgebra sᶜ)

private theorem exteriorBasis_mul_complement (s : Finset I) :
    (b.ExteriorAlgebra s * b.ExteriorAlgebra sᶜ =
      exteriorComplementSign b s • b.ExteriorAlgebra Finset.univ) ∧
    exteriorComplementSign b s * exteriorComplementSign b s = 1 := by
  let S : powersetCard I s.card := powersetCard.ofCard rfl
  let T : powersetCard I (sᶜ).card := powersetCard.ofCard rfl
  have hd : Disjoint S.val T.val := disjoint_compl_right
  have hu : (powersetCard.disjUnion hd).val = Finset.univ := by
    ext i
    simp [S, T]
  have he := ExteriorAlgebra.basis_mul_of_disjoint b S T hd
  change b.ExteriorAlgebra s * b.ExteriorAlgebra sᶜ = _ at he
  rw [hu] at he
  rcases Int.units_eq_one_or (powersetCard.permOfDisjoint hd).sign with hs | hs
  · have he' : b.ExteriorAlgebra s * b.ExteriorAlgebra sᶜ = b.ExteriorAlgebra Finset.univ := by
      simpa [hs] using he
    have hsign : exteriorComplementSign b s = 1 := by
      simp [exteriorComplementSign, he', Basis.coord_apply]
    simp [he', hsign]
  · have he' : b.ExteriorAlgebra s * b.ExteriorAlgebra sᶜ = -b.ExteriorAlgebra Finset.univ := by
      simpa [hs] using he
    have hsign : exteriorComplementSign b s = -1 := by
      simp [exteriorComplementSign, he', Basis.coord_apply]
    simp [he', hsign]

omit [Fintype I] in
private theorem cliffordBasis_mul_disjoint
    (horth : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j))
    (s t : Finset I) (h : Disjoint s t) :
    complexCliffordOrderedBasis Q b s * complexCliffordOrderedBasis Q b t =
      CliffordAlgebra.changeFormEquiv (formComparisonProof Q)
        (b.ExteriorAlgebra s * b.ExteriorAlgebra t) := by
  have hdisj : (subsetOrderList s).Disjoint (subsetOrderList t) := by
    intro i his hit
    exact (Finset.disjoint_left.mp h)
      ((subsetOrderList_mem s i).mp his) ((subsetOrderList_mem t i).mp hit)
  have hn : (subsetOrderList s ++ subsetOrderList t).Nodup :=
    List.nodup_append'.mpr ⟨subsetOrderList_nodup s, subsetOrderList_nodup t, hdisj⟩
  rw [cliffordBasis_as_list Q b horth, cliffordBasis_as_list Q b horth,
    exteriorBasis_as_list, exteriorBasis_as_list, ← List.prod_append, ← List.prod_append,
    ← List.map_append, ← List.map_append]
  exact (changeForm_coordinateProd Q b horth _ hn).symm

private theorem cliffordBasis_mul_complement
    (horth : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j)) (s : Finset I) :
    complexCliffordOrderedBasis Q b s * complexCliffordOrderedBasis Q b sᶜ =
      exteriorComplementSign b s • complexCliffordOrderedBasis Q b Finset.univ := by
  rw [cliffordBasis_mul_disjoint Q b horth s sᶜ disjoint_compl_right,
    (exteriorBasis_mul_complement b s).1, map_smul]
  rfl

/-- The top Clifford monomial multiplied by the phase making its square
one. -/
def normalizedCoordinateCliffordVolume : Cl :=
  Complex.I ^ cliffordMonomialSquareExponent (Fintype.card I) •
    complexCliffordOrderedBasis Q b Finset.univ

/-- The chosen phase makes the square of the volume element equal to one. -/
theorem normalizedCoordinateCliffordVolume_sq
    (horth : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j)) (hnorm : ∀ i, Q (b i) = -1) :
    normalizedCoordinateCliffordVolume Q b * normalizedCoordinateCliffordVolume Q b = 1 := by
  rw [normalizedCoordinateCliffordVolume, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    smul_smul, ← mul_pow, Complex.I_mul_I, complexCliffordOrderedBasis_sq Q b horth hnorm,
    Finset.card_univ, smul_smul, ← mul_pow]
  norm_num

/-- Right multiplication by the normalized volume carries each basis
monomial to the complementary monomial with the exterior sign and
the scalar prescribed by its degree. -/
theorem cliffordBasis_mul_normalizedVolume
    (horth : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j)) (hnorm : ∀ i, Q (b i) = -1)
    (s : Finset I) :
    complexCliffordOrderedBasis Q b s * normalizedCoordinateCliffordVolume Q b =
      (Complex.I ^ cliffordMonomialSquareExponent (Fintype.card I) *
        (-1 : ℂ) ^ cliffordMonomialSquareExponent s.card) •
      (exteriorComplementSign b s • complexCliffordOrderedBasis Q b sᶜ) := by
  let c := complexCliffordOrderedBasis Q b s
  let t := complexCliffordOrderedBasis Q b sᶜ
  let q := exteriorComplementSign b s
  let top := complexCliffordOrderedBasis Q b Finset.univ
  have hs : q * q = 1 := (exteriorBasis_mul_complement b s).2
  have hc : c * t = q • top := cliffordBasis_mul_complement Q b horth s
  have ht : top = q • (c * t) := by rw [hc, smul_smul, hs, one_smul]
  change c * (_ • top) = _ • (q • t)
  rw [Algebra.mul_smul_comm, ht, Algebra.mul_smul_comm, ← mul_assoc,
    show c * c = _ from complexCliffordOrderedBasis_sq Q b horth hnorm s,
    Algebra.smul_mul_assoc, one_mul]
  rw [smul_comm q ((-1 : ℂ) ^ cliffordMonomialSquareExponent s.card), smul_smul]

/-- In even dimension the commutation sign of the volume with a
coordinate monomial is the sign of its degree parity. -/
theorem normalizedVolume_mul_cliffordBasis_evenRank
    (horth : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j)) (heven : Even (Fintype.card I))
    (s : Finset I) :
    normalizedCoordinateCliffordVolume Q b * complexCliffordOrderedBasis Q b s =
      (-1 : ℂ) ^ s.card •
        (complexCliffordOrderedBasis Q b s * normalizedCoordinateCliffordVolume Q b) := by
  let top := subsetOrderList (Finset.univ : Finset I)
  have ht (i : I) : i ∈ top :=
    (subsetOrderList_mem Finset.univ i).mpr (Finset.mem_univ i)
  have he : Even top.length := by
    simpa only [top, subsetOrderList_length, Finset.card_univ] using heven
  have h := cliffordVolume_mul_coordinateProd Q b horth top
    (subsetOrderList_nodup _) ht he (subsetOrderList s)
  rw [normalizedCoordinateCliffordVolume, cliffordBasis_as_list Q b horth Finset.univ,
    cliffordBasis_as_list Q b horth s, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  rw [show _ = _ from h, subsetOrderList_length, smul_comm]

/-- The normalized Clifford volume commutes with the even algebra
in both parities of the dimension. -/
theorem normalizedCoordinateCliffordVolume_commute_even
    (horth : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j)) (x : Cl)
    (hx : x ∈ CliffordAlgebra.even Q) :
    Commute (normalizedCoordinateCliffordVolume Q b) x := by
  let l := subsetOrderList (Finset.univ : Finset I)
  let y := (l.map (fun i ↦ CliffordAlgebra.ι Q (b i))).prod
  have hl (i : I) : i ∈ l := (subsetOrderList_mem Finset.univ i).mpr (Finset.mem_univ i)
  have hn : l.Nodup := subsetOrderList_nodup _
  have hlen : l.length = Fintype.card I := by
    rw [show l = subsetOrderList Finset.univ from rfl, subsetOrderList_length, Finset.card_univ]
  have hc : Commute y x := by
    rcases Nat.even_or_odd (Fintype.card I) with he | ho
    · exact cliffordVolume_commute_even Q b horth l hn hl (hlen.symm ▸ he) x hx
    · have hp : Even (l.length - 1) := by
        obtain ⟨k, hk⟩ := ho
        exact ⟨k, by omega⟩
      have hcoord (i : I) : Commute y (CliffordAlgebra.ι Q (b i)) := by
        have h := cliffordCoordinate_mul_prod_of_mem Q b horth i l hn (hl i)
        rw [hp.neg_one_pow, one_smul] at h
        exact h.symm
      have hvec (v : V) : Commute y (CliffordAlgebra.ι Q v) := by
        have hv : CliffordAlgebra.ι Q v = ∑ i, b.repr v i • CliffordAlgebra.ι Q (b i) := by
          conv_lhs => rw [← b.sum_repr v]
          simp only [map_sum, map_smul]
        change y * CliffordAlgebra.ι Q v = CliffordAlgebra.ι Q v * y
        rw [hv, Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, (hcoord i).eq]
      change x ∈ CliffordAlgebra.evenOdd Q 0 at hx
      refine CliffordAlgebra.even_induction Q (motive := fun z _ ↦ Commute y z) ?_ ?_ ?_ x hx
      · intro a
        exact (Algebra.commutes a y).symm
      · intro u v _ _ hu hv
        exact hu.add_right hv
      · intro u v z _ hz
        exact ((hvec u).mul_right (hvec v)).mul_right hz
  change normalizedCoordinateCliffordVolume Q b * x = x * normalizedCoordinateCliffordVolume Q b
  rw [normalizedCoordinateCliffordVolume, cliffordBasis_as_list Q b horth Finset.univ,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  exact congrArg (fun z : Cl ↦ Complex.I ^ cliffordMonomialSquareExponent (Fintype.card I) • z) hc.eq

section Middle

variable (Qm : QuadraticForm ℂ (I → ℂ))

local notation "b₀" => Pi.basisFun ℂ I

private theorem exteriorComplementSign_middle (m : ℕ) (h : m + m = Fintype.card I)
    (s : powersetCard I m) :
    exteriorComplementSign (Pi.basisFun ℂ I) s.val = orthogonalHodgeSign h s := by
  change (Pi.basisFun ℂ I).ExteriorAlgebra.coord Finset.univ
      ((Pi.basisFun ℂ I).ExteriorAlgebra s.val * (Pi.basisFun ℂ I).ExteriorAlgebra s.valᶜ) =
    (Pi.basisFun ℂ I).ExteriorAlgebra.coord Finset.univ
      ((↑((Pi.basisFun ℂ I).exteriorPower m s) : ExteriorAlgebra ℂ (I → ℂ)) *
        ↑((Pi.basisFun ℂ I).exteriorPower m (powersetCard.compl h s)))
  rw [← ExteriorAlgebra.basis_eq_coe_basis, ← ExteriorAlgebra.basis_eq_coe_basis]
  rfl

/-- In middle degree, right multiplication by Clifford volume is a
single nonzero scalar times the orthogonal Hodge operator. -/
theorem exteriorPowerToClifford_mul_volume_middle
    (horth : ∀ i j, i ≠ j → Qm.IsOrtho (b₀ i) (b₀ j)) (hnorm : ∀ i, Qm (b₀ i) = -1)
    (m : ℕ) (h : m + m = Fintype.card I) (x : ⋀[ℂ]^m (I → ℂ)) :
    exteriorPowerToClifford Qm m x * normalizedCoordinateCliffordVolume Qm b₀ =
      (Complex.I ^ cliffordMonomialSquareExponent (Fintype.card I) *
        (-1 : ℂ) ^ cliffordMonomialSquareExponent m) •
        exteriorPowerToClifford Qm m (orthogonalHodgeOperator m x) := by
  let L := (LinearMap.mulRight ℂ (normalizedCoordinateCliffordVolume Qm b₀)).comp
      (exteriorPowerToClifford Qm m)
  let a := Complex.I ^ cliffordMonomialSquareExponent (Fintype.card I) *
    (-1 : ℂ) ^ cliffordMonomialSquareExponent m
  let R := a • (exteriorPowerToClifford Qm m).comp (orthogonalHodgeOperator m)
  suffices L = R from LinearMap.congr_fun this x
  apply ((Pi.basisFun ℂ I).exteriorPower m).ext
  intro s
  change exteriorPowerToClifford Qm m ((Pi.basisFun ℂ I).exteriorPower m s) *
      normalizedCoordinateCliffordVolume Qm b₀ =
    a • exteriorPowerToClifford Qm m
      (orthogonalHodgeOperator m ((Pi.basisFun ℂ I).exteriorPower m s))
  rw [exteriorPowerToClifford_coordinateBasis, cliffordBasis_mul_normalizedVolume Qm b₀ horth hnorm,
    orthogonalHodgeOperator_basis h s, map_smul, exteriorPowerToClifford_coordinateBasis,
    exteriorComplementSign_middle, powersetCard.card_eq s]
  rfl

end Middle

end Langlands.RealCoveringGroups
