import LanglandsLean.RepresentationTheory.RealCoveringGroups.CliffordExteriorMonomials
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.EvenEquiv

/-! # The Clifford algebra of the paired negative coordinate form

For each ordered pair of original coordinates $x,y$, write
$u=x+iy$ and $v=-x+iy$. Then $vu=-x^2-y^2$. The two
isotropic coordinate vectors act by exterior multiplication and
contraction, respectively. Their Clifford action is therefore the
full endomorphism algebra of the exterior space.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

/-! ## Coordinate exterior multiplication and contraction generate all endomorphisms

For each coordinate, the two compositions of multiplication and contraction
project respectively onto the monomials containing and omitting that
coordinate. The ordered product of the appropriate projections selects one
exterior basis vector. Contraction takes that vector to the scalar unit
and exterior multiplication then produces any chosen basis vector.
-/

section
open CliffordAlgebra Module
variable {I V : Type*} [LinearOrder I] [AddCommGroup V] [Module ℂ V]
  (b : Basis I ℂ V)
local notation "E" => ExteriorAlgebra ℂ V
local notation "Q₀" => (0 : QuadraticForm ℂ V)
local notation "EndE" => Module.End ℂ E

private def create (i : I) : EndE :=
  LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (b i))

private def contract (i : I) : EndE :=
  CliffordAlgebra.contractLeft (b.coord i)

omit [LinearOrder I] in
private theorem wedgeWord_cons (i : I) (l : List I) :
    exteriorWedgeWord b (i :: l) = create b i (exteriorWedgeWord b l) := rfl

omit [LinearOrder I] in
private theorem contract_create (i : I) (x : E) :
    contract b i (create b i x) = x - create b i (contract b i x) := by
  change CliffordAlgebra.contractLeft (Q := Q₀) (b.coord i)
      (CliffordAlgebra.ι Q₀ (b i) * x) =
    x - CliffordAlgebra.ι Q₀ (b i) * CliffordAlgebra.contractLeft (b.coord i) x
  rw [CliffordAlgebra.contractLeft_ι_mul]
  simp

omit [LinearOrder I] in
private theorem contract_wedgeWord_of_notMem (i : I) (l : List I) (h : i ∉ l) :
    contract b i (exteriorWedgeWord b l) = 0 := by
  induction l with
  | nil => simp [contract, exteriorWedgeWord]
  | cons j l ih =>
    have hij : j ≠ i := fun he ↦ h (List.mem_cons.mpr (Or.inl he.symm))
    have hil : i ∉ l := fun hl ↦ h (List.mem_cons.mpr (Or.inr hl))
    change CliffordAlgebra.contractLeft (Q := Q₀) (b.coord i)
      (CliffordAlgebra.ι Q₀ (b j) * exteriorWedgeWord b l) = 0
    rw [CliffordAlgebra.contractLeft_ι_mul]
    have hzero : (b.coord i) (b j) = 0 := by simp [Basis.coord_apply, hij]
    rw [hzero, zero_smul, show CliffordAlgebra.contractLeft (b.coord i) (exteriorWedgeWord b l) = 0
      from ih hil, mul_zero, sub_zero]

omit [LinearOrder I] in
private theorem create_wedgeWord_of_mem (i : I) (l : List I) (h : i ∈ l) :
    create b i (exteriorWedgeWord b l) = 0 := by
  induction l with
  | nil => simp at h
  | cons j l ih =>
    change ExteriorAlgebra.ι ℂ (b i) *
      (ExteriorAlgebra.ι ℂ (b j) * exteriorWedgeWord b l) = 0
    rcases List.mem_cons.mp h with rfl | hl
    · rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]
    · have hcomm : ExteriorAlgebra.ι ℂ (b i) * ExteriorAlgebra.ι ℂ (b j) =
          -(ExteriorAlgebra.ι ℂ (b j) * ExteriorAlgebra.ι ℂ (b i)) :=
        CliffordAlgebra.ι_mul_ι_comm_of_isOrtho (Q := Q₀) (by simp [QuadraticMap.isOrtho_def])
      rw [← mul_assoc, hcomm, neg_mul, mul_assoc,
        show ExteriorAlgebra.ι ℂ (b i) * exteriorWedgeWord b l = 0 from ih hl, mul_zero, neg_zero]

private def exteriorCoordinateProjection (s : Finset I) (i : I) : EndE :=
  if i ∈ s then create b i * contract b i else contract b i * create b i

private theorem projection_wedgeWord (s : Finset I) (i : I) (l : List I) :
    exteriorCoordinateProjection b s i (exteriorWedgeWord b l) =
      if (i ∈ s ↔ i ∈ l) then exteriorWedgeWord b l else 0 := by
  by_cases hs : i ∈ s <;> by_cases hl : i ∈ l
  · simp only [exteriorCoordinateProjection, hs, hl, if_true, iff_self, Module.End.mul_apply]
    have h := contract_create b i (exteriorWedgeWord b l)
    rw [create_wedgeWord_of_mem b i l hl, map_zero] at h
    exact (sub_eq_zero.mp h.symm).symm
  · simp only [exteriorCoordinateProjection, hs, hl, if_true, if_false,
      true_iff, Module.End.mul_apply]
    rw [contract_wedgeWord_of_notMem b i l hl, map_zero]
  · simp only [exteriorCoordinateProjection, hs, hl, if_false, false_iff, not_true_eq_false,
      Module.End.mul_apply]
    rw [create_wedgeWord_of_mem b i l hl, map_zero]
  · simp only [exteriorCoordinateProjection, hs, hl, if_false, if_true, iff_self,
      Module.End.mul_apply]
    rw [contract_create, contract_wedgeWord_of_notMem b i l hl, map_zero, sub_zero]

private theorem projectionWord_fixed (s t : Finset I) (l : List I)
    (h : ∀ i ∈ l, i ∈ s ↔ i ∈ t) :
    (l.map (exteriorCoordinateProjection b s)).prod (b.ExteriorAlgebra t) =
      b.ExteriorAlgebra t := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have ht := ih (fun j hj ↦ h j (List.mem_cons_of_mem _ hj))
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, ht]
    rw [exteriorBasis_eq_wedgeWord, projection_wedgeWord, if_pos]
    simpa only [mem_exteriorIndexList] using h i List.mem_cons_self

private theorem projectionWord_zero_of_mismatch (s t : Finset I) (l : List I)
    (h : ∃ i ∈ l, ¬ (i ∈ s ↔ i ∈ t)) :
    (l.map (exteriorCoordinateProjection b s)).prod (b.ExteriorAlgebra t) = 0 := by
  induction l with
  | nil => simp at h
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]
    by_cases ht : ∃ j ∈ l, ¬ (j ∈ s ↔ j ∈ t)
    · rw [ih ht, map_zero]
    · have hbad : ¬ (i ∈ s ↔ i ∈ t) := by
        obtain ⟨j, hj, hbad⟩ := h
        rcases List.mem_cons.mp hj with rfl | hj
        · exact hbad
        · exact (ht ⟨j, hj, hbad⟩).elim
      have hl : ∀ j ∈ l, j ∈ s ↔ j ∈ t := fun j hj ↦ by
        by_contra hj'
        exact ht ⟨j, hj, hj'⟩
      rw [projectionWord_fixed b s t l hl, exteriorBasis_eq_wedgeWord, projection_wedgeWord, if_neg]
      simpa only [mem_exteriorIndexList] using hbad

omit [LinearOrder I] in
private theorem contractionWord_apply (l : List I) (hl : l.Nodup) :
    (l.reverse.map (contract b)).prod (exteriorWedgeWord b l) = 1 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have hil := List.nodup_cons.mp hl
    rw [List.reverse_cons, List.map_append, List.prod_append]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Module.End.mul_apply]
    rw [wedgeWord_cons, contract_create, contract_wedgeWord_of_notMem b i l hil.1,
      map_zero, sub_zero, ih hil.2]

omit [LinearOrder I] in
private theorem creationWord_apply_one (l : List I) :
    (l.map (create b)).prod (1 : E) = exteriorWedgeWord b l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, Module.End.mul_apply, ih, wedgeWord_cons]

/-- A complex subalgebra of exterior endomorphisms which contains every
basis-vector multiplication and every dual-coordinate contraction is
the full endomorphism algebra. -/
theorem exteriorEndo_subalgebra_eq_top [Fintype I]
    (A : Subalgebra ℂ EndE)
    (hc : ∀ i, LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (b i)) ∈ A)
    (hd : ∀ i, CliffordAlgebra.contractLeft (Q := Q₀) (b.coord i) ∈ A) :
    A = ⊤ := by
  classical
  let P (t : Finset I) : EndE :=
    ((exteriorIndexList Finset.univ).map (exteriorCoordinateProjection b t)).prod
  let M (s t : Finset I) : EndE :=
    ((exteriorIndexList s).map (create b)).prod *
      (((exteriorIndexList t).reverse.map (contract b)).prod * P t)
  have hP (t : Finset I) : P t ∈ A := by
    apply A.list_prod_mem
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    unfold exteriorCoordinateProjection
    split
    · exact A.mul_mem (hc i) (hd i)
    · exact A.mul_mem (hd i) (hc i)
  have hM (s t : Finset I) : M s t ∈ A := by
    refine A.mul_mem (A.list_prod_mem ?_) (A.mul_mem (A.list_prod_mem ?_) (hP t))
    · intro x hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact hc i
    · intro x hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact hd i
  have hcoord (s t u : Finset I) : M s t (b.ExteriorAlgebra u) =
      if u = t then b.ExteriorAlgebra s else 0 := by
    by_cases h : u = t
    · subst u
      rw [if_pos rfl]
      have hp : P t (b.ExteriorAlgebra t) = b.ExteriorAlgebra t :=
        projectionWord_fixed b t t _ (fun _ _ ↦ Iff.rfl)
      simp only [M, Module.End.mul_apply, hp]
      rw [exteriorBasis_eq_wedgeWord b t, contractionWord_apply b _ (nodup_exteriorIndexList t),
        creationWord_apply_one, exteriorBasis_eq_wedgeWord]
    · have hne : ∃ i : I, ¬ (i ∈ t ↔ i ∈ u) := by
        by_contra! hh
        exact h ((Finset.ext hh).symm)
      obtain ⟨i, hi⟩ := hne
      have h0 : P t (b.ExteriorAlgebra u) = 0 :=
        projectionWord_zero_of_mismatch b t u _
          ⟨i, (mem_exteriorIndexList Finset.univ i).mpr (Finset.mem_univ i), hi⟩
      simp [M, Module.End.mul_apply, h, h0]
  apply top_unique
  intro f _
  have hf : f = ∑ t : Finset I, ∑ s : Finset I,
      (b.ExteriorAlgebra.repr (f (b.ExteriorAlgebra t)) s) • M s t := by
    apply b.ExteriorAlgebra.ext
    intro u
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, hcoord]
    rw [Finset.sum_eq_single u]
    · simp
    · intro v hv hvu
      simp [Ne.symm hvu]
    · simp
  rw [hf]
  refine A.sum_mem fun t _ ↦ A.sum_mem fun s _ ↦ ?_
  exact A.smul_mem (hM s t) _

/-- A Clifford action on an exterior space is surjective if its image
contains the basis creation and contraction operators. -/
theorem cliffordExteriorAction_surjective [Fintype I]
    {M : Type*} [AddCommGroup M] [Module ℂ M] (Q : QuadraticForm ℂ M)
    (F : CliffordAlgebra Q →ₐ[ℂ] EndE)
    (hc : ∀ i, LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (b i)) ∈ F.range)
    (hd : ∀ i, CliffordAlgebra.contractLeft (Q := Q₀) (b.coord i) ∈ F.range) :
    Function.Surjective F :=
  (F.range_eq_top).mp (exteriorEndo_subalgebra_eq_top b F.range hc hd)

/-- In twice the dimension of the exterior generating space, a
Clifford action containing creation and contraction is an algebra
isomorphism onto the endomorphisms of the exterior space. -/
def cliffordExteriorActionEquiv [Fintype I]
    {J M : Type*} [Fintype J] [LinearOrder J] [AddCommGroup M] [Module ℂ M]
    (a : Basis J ℂ M) (h : Fintype.card J = 2 * Fintype.card I) (Q : QuadraticForm ℂ M)
    (F : CliffordAlgebra Q →ₐ[ℂ] EndE)
    (hc : ∀ i, LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (b i)) ∈ F.range)
    (hd : ∀ i, CliffordAlgebra.contractLeft (Q := Q₀) (b.coord i) ∈ F.range) :
    CliffordAlgebra Q ≃ₐ[ℂ] EndE := by
  letI : Invertible (2 : ℂ) := invertibleOfNonzero (by norm_num)
  let B := a.ExteriorAlgebra.map (CliffordAlgebra.equivExterior Q).symm
  letI : FiniteDimensional ℂ (CliffordAlgebra Q) := Module.Finite.of_basis B
  letI : FiniteDimensional ℂ E := Module.Finite.of_basis b.ExteriorAlgebra
  have hdims : finrank ℂ (CliffordAlgebra Q) = finrank ℂ EndE := by
    rw [Module.finrank_eq_card_basis B, Module.finrank_linearMap,
      Module.finrank_eq_card_basis b.ExteriorAlgebra, Fintype.card_finset,
      Fintype.card_finset, h, two_mul, pow_add]
  have hs := cliffordExteriorAction_surjective b Q F hc hd
  have hi : Function.Injective F :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdims (f := F.toLinearMap)).mpr hs
  exact AlgEquiv.ofBijective F ⟨hi, hs⟩
end

/-! ## The exterior algebra action of a complex Clifford algebra

Exterior multiplication and contraction realize the action in paired
coordinates. A remaining orthogonal coordinate acts by the grade
involution multiplied by the imaginary unit.
-/

section
open CliffordAlgebra Module
variable {V M : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]
local notation "E" => ExteriorAlgebra ℂ V
local notation "Q₀" => (0 : QuadraticForm ℂ V)

/-- The grade involution is the identity on even exterior degree and
minus the identity on odd exterior degree. -/
abbrev exteriorParity : Module.End ℂ (ExteriorAlgebra ℂ V) :=
  (CliffordAlgebra.involute (Q := (0 : QuadraticForm ℂ V))).toLinearMap

/-- Creation by a vector and contraction by a covector, viewed together
as a linear endomorphism of the exterior algebra. -/
def exteriorCreationContraction (v : V) (d : Module.Dual ℂ V) : Module.End ℂ E :=
  LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ v) + CliffordAlgebra.contractLeft d

theorem exteriorCreationContraction_square (v : V) (d : Module.Dual ℂ V) (x : E) :
    exteriorCreationContraction v d (exteriorCreationContraction v d x) = d v • x := by
  change ExteriorAlgebra.ι ℂ v *
      (ExteriorAlgebra.ι ℂ v * x + CliffordAlgebra.contractLeft d x) +
      CliffordAlgebra.contractLeft d (ExteriorAlgebra.ι ℂ v * x +
        CliffordAlgebra.contractLeft d x) = _
  rw [mul_add, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul, zero_add, map_add,
    CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_contractLeft, add_zero]
  abel

private theorem exteriorParity_contractLeft (d : Module.Dual ℂ V) (x : E) :
    exteriorParity (CliffordAlgebra.contractLeft d x) =
      -CliffordAlgebra.contractLeft d (exteriorParity x) := by
  change CliffordAlgebra.involute (CliffordAlgebra.contractLeft d x) =
    -CliffordAlgebra.contractLeft d (CliffordAlgebra.involute x)
  induction x using CliffordAlgebra.left_induction with
  | algebraMap =>
    simp [CliffordAlgebra.contractLeft_algebraMap]
  | add a b ha hb =>
    rw [map_add, map_add, map_add, map_add, ha, hb, neg_add]
  | ι_mul v x hx =>
    rw [CliffordAlgebra.contractLeft_ι_mul, map_sub, map_smul, map_mul,
      CliffordAlgebra.involute_ι, hx, neg_mul, mul_neg, neg_neg, map_mul,
      CliffordAlgebra.involute_ι, neg_mul, map_neg, neg_neg, CliffordAlgebra.contractLeft_ι_mul]

theorem exteriorParity_creationContraction (v : V) (d : Module.Dual ℂ V) (x : E) :
    exteriorParity (exteriorCreationContraction v d x) =
      -exteriorCreationContraction v d (exteriorParity x) := by
  change CliffordAlgebra.involute (ExteriorAlgebra.ι ℂ v * x +
    CliffordAlgebra.contractLeft d x) = -(_ * _ + _)
  have h := exteriorParity_contractLeft d x
  change CliffordAlgebra.involute (CliffordAlgebra.contractLeft d x) =
    -CliffordAlgebra.contractLeft d (CliffordAlgebra.involute x) at h
  rw [map_add, map_mul, CliffordAlgebra.involute_ι, neg_mul, h, neg_add]
  rfl

private def exteriorSpinGenerator (a : M →ₗ[ℂ] V) (b : M →ₗ[ℂ] Module.Dual ℂ V)
    (c : M →ₗ[ℂ] ℂ) : M →ₗ[ℂ] Module.End ℂ E where
  toFun x := exteriorCreationContraction (a x) (b x) + (Complex.I * c x) • exteriorParity
  map_add' x y := by
    refine LinearMap.ext fun u ↦ ?_
    simp only [exteriorCreationContraction, LinearMap.add_apply, map_add,
      LinearMap.mulLeft_apply, add_mul, mul_add, add_smul, LinearMap.smul_apply]
    abel
  map_smul' z x := by
    refine LinearMap.ext fun u ↦ ?_
    simp only [exteriorCreationContraction, LinearMap.add_apply, map_smul,
      LinearMap.mulLeft_apply, smul_mul_assoc, LinearMap.smul_apply, RingHom.id_apply,
      smul_eq_mul, smul_add, smul_smul]
    congr 1
    ring

/-- The Clifford action on the exterior algebra for a paired vector and
covector and an optional orthogonal coordinate of quadratic value minus
one. The latter coordinate is zero in the even-dimensional realization. -/
def cliffordSpinExteriorAction (Q : QuadraticForm ℂ M)
    (a : M →ₗ[ℂ] V) (b : M →ₗ[ℂ] Module.Dual ℂ V) (c : M →ₗ[ℂ] ℂ)
    (hQ : ∀ x, Q x = b x (a x) - c x ^ 2) :
    CliffordAlgebra Q →ₐ[ℂ] Module.End ℂ E :=
  CliffordAlgebra.lift Q ⟨exteriorSpinGenerator a b c, fun x ↦ by
    refine LinearMap.ext fun u ↦ ?_
    let T := exteriorCreationContraction (a x) (b x)
    let z := Complex.I * c x
    change T (T u + z • exteriorParity u) +
      z • exteriorParity (T u + z • exteriorParity u) = Q x • u
    have hzz : z * z = -(c x ^ 2) := by
      dsimp [z]
      rw [mul_mul_mul_comm, Complex.I_mul_I, neg_one_mul, pow_two]
    rw [map_add, map_smul, map_add, map_smul,
      exteriorCreationContraction_square, exteriorParity_creationContraction]
    have hp : exteriorParity (exteriorParity u) = u := CliffordAlgebra.involute_involute u
    rw [hp, smul_add, smul_neg, smul_smul, hzz, hQ, sub_smul, neg_smul]
    abel⟩

theorem cliffordSpinExteriorAction_ι (Q : QuadraticForm ℂ M)
    (a : M →ₗ[ℂ] V) (b : M →ₗ[ℂ] Module.Dual ℂ V) (c : M →ₗ[ℂ] ℂ)
    (hQ : ∀ x, Q x = b x (a x) - c x ^ 2) (x : M) :
    cliffordSpinExteriorAction Q a b c hQ (CliffordAlgebra.ι Q x) =
      exteriorCreationContraction (a x) (b x) + (Complex.I * c x) • exteriorParity :=
  CliffordAlgebra.lift_ι_apply _ _ _
end
open CliffordAlgebra LinearMap Module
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

local notation "Ue" => ExteriorAlgebra ℂ U
local notation "EndU" => Module.End ℂ Ue
local notation "P" => (exteriorParity : EndU)
local notation "Q₁" => CliffordAlgebra.EquivEven.Q' Q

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

/-- In one higher dimension the even Clifford action is an algebra
isomorphism onto the endomorphism algebra of the same exterior space. -/
def pairedAugmentedEvenCliffordExteriorEquiv :
    CliffordAlgebra.even Q₁ ≃ₐ[ℂ] EndU :=
  ((CliffordAlgebra.equivEven Q).symm.trans (pairedNegativeCliffordExteriorEquiv I)).trans
    ((exteriorParityPhase I).conjAlgEquiv ℂ)

end Langlands.RealCoveringGroups
