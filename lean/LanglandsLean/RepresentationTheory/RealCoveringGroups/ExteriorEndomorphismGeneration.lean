import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fintype.Powerset
import Mathlib.Analysis.Complex.Basic

/-! # Coordinate exterior multiplication and contraction generate all endomorphisms

For each coordinate, the two compositions of multiplication and contraction
project respectively onto the monomials containing and omitting that
coordinate. The ordered product of the appropriate projections selects one
exterior basis vector. Contraction takes that vector to the scalar unit
and exterior multiplication then produces any chosen basis vector.
-/

noncomputable section

open CliffordAlgebra Module

namespace Langlands.RealCoveringGroups

variable {I V : Type*} [LinearOrder I] [AddCommGroup V] [Module ℂ V]
  (b : Basis I ℂ V)

local notation "E" => ExteriorAlgebra ℂ V
local notation "Q₀" => (0 : QuadraticForm ℂ V)
local notation "EndE" => Module.End ℂ E

private def wedgeWord (l : List I) : E :=
  (l.map fun i ↦ ExteriorAlgebra.ι ℂ (b i)).prod

private def create (i : I) : EndE :=
  LinearMap.mulLeft ℂ (ExteriorAlgebra.ι ℂ (b i))

private def contract (i : I) : EndE :=
  CliffordAlgebra.contractLeft (b.coord i)

omit [LinearOrder I] in
private theorem wedgeWord_cons (i : I) (l : List I) :
    wedgeWord b (i :: l) = create b i (wedgeWord b l) := rfl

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
    contract b i (wedgeWord b l) = 0 := by
  induction l with
  | nil => simp [contract, wedgeWord]
  | cons j l ih =>
    have hij : j ≠ i := fun he ↦ h (List.mem_cons.mpr (Or.inl he.symm))
    have hil : i ∉ l := fun hl ↦ h (List.mem_cons.mpr (Or.inr hl))
    change CliffordAlgebra.contractLeft (Q := Q₀) (b.coord i)
      (CliffordAlgebra.ι Q₀ (b j) * wedgeWord b l) = 0
    rw [CliffordAlgebra.contractLeft_ι_mul]
    have hzero : (b.coord i) (b j) = 0 := by simp [Basis.coord_apply, hij]
    rw [hzero, zero_smul, show CliffordAlgebra.contractLeft (b.coord i) (wedgeWord b l) = 0
      from ih hil, mul_zero, sub_zero]

omit [LinearOrder I] in
private theorem create_wedgeWord_of_mem (i : I) (l : List I) (h : i ∈ l) :
    create b i (wedgeWord b l) = 0 := by
  induction l with
  | nil => simp at h
  | cons j l ih =>
    change ExteriorAlgebra.ι ℂ (b i) *
      (ExteriorAlgebra.ι ℂ (b j) * wedgeWord b l) = 0
    rcases List.mem_cons.mp h with rfl | hl
    · rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]
    · have hcomm : ExteriorAlgebra.ι ℂ (b i) * ExteriorAlgebra.ι ℂ (b j) =
          -(ExteriorAlgebra.ι ℂ (b j) * ExteriorAlgebra.ι ℂ (b i)) :=
        CliffordAlgebra.ι_mul_ι_comm_of_isOrtho (Q := Q₀) (by simp [QuadraticMap.isOrtho_def])
      rw [← mul_assoc, hcomm, neg_mul, mul_assoc,
        show ExteriorAlgebra.ι ℂ (b i) * wedgeWord b l = 0 from ih hl, mul_zero, neg_zero]

private def exteriorCoordinateProjection (s : Finset I) (i : I) : EndE :=
  if i ∈ s then create b i * contract b i else contract b i * create b i

private theorem projection_wedgeWord (s : Finset I) (i : I) (l : List I) :
    exteriorCoordinateProjection b s i (wedgeWord b l) =
      if (i ∈ s ↔ i ∈ l) then wedgeWord b l else 0 := by
  by_cases hs : i ∈ s <;> by_cases hl : i ∈ l
  · simp only [exteriorCoordinateProjection, hs, hl, if_true, iff_self, Module.End.mul_apply]
    have h := contract_create b i (wedgeWord b l)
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

private def exteriorIndexList (s : Finset I) : List I :=
  List.ofFn fun j : Fin s.card ↦ (s.orderIsoOfFin rfl j : I)

private theorem mem_exteriorIndexList (s : Finset I) (i : I) :
    i ∈ exteriorIndexList s ↔ i ∈ s := by
  simp only [exteriorIndexList, List.mem_ofFn]
  constructor
  · rintro ⟨j, rfl⟩
    exact (s.orderIsoOfFin rfl j).property
  · intro hi
    obtain ⟨j, hj⟩ := (s.orderIsoOfFin rfl).surjective ⟨i, hi⟩
    exact ⟨j, congrArg Subtype.val hj⟩

private theorem nodup_exteriorIndexList (s : Finset I) :
    (exteriorIndexList s).Nodup :=
  List.nodup_ofFn_ofInjective
    (fun _ _ h ↦ (s.orderIsoOfFin rfl).injective (Subtype.ext h))

private theorem exteriorBasis_eq_wedgeWord (s : Finset I) :
    b.ExteriorAlgebra s = wedgeWord b (exteriorIndexList s) := by
  rw [ExteriorAlgebra.basis_apply_ofCard b (s := s) (n := s.card) rfl]
  change ExteriorAlgebra.ιMulti ℂ s.card (fun j ↦ b (s.orderIsoOfFin rfl j : I)) = _
  rw [ExteriorAlgebra.ιMulti_apply]
  simp only [wedgeWord, exteriorIndexList, List.map_ofFn]
  rfl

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
    (l.reverse.map (contract b)).prod (wedgeWord b l) = 1 := by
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
    (l.map (create b)).prod (1 : E) = wedgeWord b l := by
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

end Langlands.RealCoveringGroups
