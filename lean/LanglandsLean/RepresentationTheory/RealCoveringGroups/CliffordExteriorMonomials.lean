import Mathlib.Algebra.CharP.Invertible
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.CliffordAlgebra.Even
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.Data.Real.Basic
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.CliffordVectorProducts

/-! # Exterior coordinates for products of mutually orthogonal vectors -/

noncomputable section

open CliffordAlgebra LinearMap Module Set
open scoped BigOperators

namespace Langlands.RealCoveringGroups

/-- An isometry carries the even Clifford subalgebra into the even subalgebra. -/
theorem cliffordMap_mem_even {k V W : Type*} [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {Q : QuadraticForm k V} {Q' : QuadraticForm k W}
    (f : Q →qᵢ Q') {x : CliffordAlgebra Q}
    (hx : x ∈ CliffordAlgebra.even Q) : CliffordAlgebra.map f x ∈ CliffordAlgebra.even Q' := by
  change x ∈ CliffordAlgebra.evenOdd Q 0 at hx
  refine CliffordAlgebra.even_induction Q
    (motive := fun y _ ↦ CliffordAlgebra.map f y ∈ CliffordAlgebra.even Q')
    ?_ ?_ ?_ x hx
  · intro c
    rw [AlgHom.commutes]
    exact (CliffordAlgebra.even Q').algebraMap_mem c
  · intro x y _ _ hx hy
    rw [map_add]
    exact (CliffordAlgebra.even Q').add_mem hx hy
  · intro u v x _ hx
    rw [map_mul, map_mul, CliffordAlgebra.map_apply_ι, CliffordAlgebra.map_apply_ι]
    exact (CliffordAlgebra.even Q').mul_mem
      (CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero Q' _ _) hx

section
variable {I : Type*} [LinearOrder I]

/-- Increasing enumeration of the indices of an exterior basis vector. -/
def exteriorIndexList (s : Finset I) : List I :=
  List.ofFn fun j : Fin s.card ↦ (s.orderIsoOfFin rfl j : I)

theorem mem_exteriorIndexList (s : Finset I) (i : I) :
    i ∈ exteriorIndexList s ↔ i ∈ s := by
  simp only [exteriorIndexList, List.mem_ofFn]
  constructor
  · rintro ⟨j, rfl⟩
    exact (s.orderIsoOfFin rfl j).property
  · intro hi
    obtain ⟨j, hj⟩ := (s.orderIsoOfFin rfl).surjective ⟨i, hi⟩
    exact ⟨j, congrArg Subtype.val hj⟩

theorem nodup_exteriorIndexList (s : Finset I) :
    (exteriorIndexList s).Nodup :=
  List.nodup_ofFn_ofInjective
    (fun _ _ h ↦ (s.orderIsoOfFin rfl).injective (Subtype.ext h))

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] (b : Basis I R V)

/-- The exterior product of the indicated basis vectors, in list order. -/
def exteriorWedgeWord (l : List I) : ExteriorAlgebra R V :=
  (l.map fun i ↦ ExteriorAlgebra.ι R (b i)).prod

theorem exteriorBasis_eq_wedgeWord (s : Finset I) :
    b.ExteriorAlgebra s = exteriorWedgeWord b (exteriorIndexList s) := by
  rw [ExteriorAlgebra.basis_apply_ofCard b (s := s) (n := s.card) rfl]
  change ExteriorAlgebra.ιMulti R s.card (fun j ↦ b (s.orderIsoOfFin rfl j : I)) = _
  rw [ExteriorAlgebra.ιMulti_apply]
  simp only [exteriorWedgeWord, exteriorIndexList, List.map_ofFn]
  rfl

end

variable {R M : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup M] [Module R M]

omit [Invertible (2 : R)] in
private theorem contractLeft_list_prod_eq_zero (Q : QuadraticForm R M)
    (d : Module.Dual R M) (l : List M) (h : ∀ v ∈ l, d v = 0) :
    CliffordAlgebra.contractLeft d (l.map (CliffordAlgebra.ι Q)).prod = 0 := by
  induction l with
  | nil => simp
  | cons v l ih =>
    have hv := h v (List.mem_cons_self ..)
    have hl := ih (fun w hw ↦ h w (List.mem_cons_of_mem _ hw))
    simp only [List.map_cons, List.prod_cons]
    rw [CliffordAlgebra.contractLeft_ι_mul, hv, hl, zero_smul, mul_zero, sub_zero]

private theorem associated_changeForm_proof (Q : QuadraticForm R M) :
    Q.associated.toQuadraticMap = Q - 0 := by
  rw [sub_zero]
  exact QuadraticMap.toQuadraticMap_associated R Q

/-- The change of quadratic form from the exterior algebra to the
given Clifford algebra is the identity on ordered monomials whose
factors are pairwise orthogonal. -/
theorem exteriorToClifford_orthogonal_prod (Q : QuadraticForm R M)
    (l : List M) (h : l.Pairwise Q.IsOrtho) :
    CliffordAlgebra.changeFormEquiv (associated_changeForm_proof Q)
      (l.map (ExteriorAlgebra.ι R)).prod = (l.map (CliffordAlgebra.ι Q)).prod := by
  change CliffordAlgebra.changeForm (associated_changeForm_proof Q)
    (l.map (ExteriorAlgebra.ι R)).prod = _
  induction l with
  | nil => simp
  | cons v l ih =>
    rw [List.pairwise_cons] at h
    simp only [List.map_cons, List.prod_cons]
    rw [CliffordAlgebra.changeForm_ι_mul, ih h.2, contractLeft_list_prod_eq_zero, sub_zero]
    intro w hw
    exact QuadraticMap.associated_isOrtho.mpr (h.1 w hw)

/-- The degree-k exterior power maps linearly to the Clifford algebra.
On a wedge of mutually orthogonal vectors it gives their ordered product. -/
def exteriorPowerToClifford (Q : QuadraticForm R M) (k : ℕ) :
    (⋀[R]^k M) →ₗ[R] CliffordAlgebra Q :=
  (CliffordAlgebra.changeFormEquiv (associated_changeForm_proof Q)).toLinearMap.comp
    (ExteriorAlgebra.exteriorPower R k M).subtype

theorem exteriorPowerToClifford_ιMulti (Q : QuadraticForm R M) {k : ℕ}
    (v : Fin k → M) (h : ∀ i j, i ≠ j → Q.IsOrtho (v i) (v j)) :
    exteriorPowerToClifford Q k (exteriorPower.ιMulti R k v) =
      (List.ofFn fun i ↦ CliffordAlgebra.ι Q (v i)).prod := by
  change CliffordAlgebra.changeFormEquiv (associated_changeForm_proof Q)
    (ExteriorAlgebra.ιMulti R k v) = _
  rw [ExteriorAlgebra.ιMulti_apply]
  have hp : (List.ofFn v).Pairwise Q.IsOrtho := List.pairwise_ofFn.mpr
    (fun i j hij ↦ h i j (ne_of_lt hij))
  simpa only [List.map_ofFn, Function.comp_def] using
    exteriorToClifford_orthogonal_prod Q (List.ofFn v) hp

/-- The map to Clifford monomials is equivariant for quadratic
isometries on every exterior power. -/
theorem exteriorPowerToClifford_intertwines {I : Type*} [LinearOrder I]
    (Q : QuadraticForm R M) (b : Basis I R M)
    (hb : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j)) (k : ℕ) (f : Q →qᵢ Q) :
    (exteriorPowerToClifford Q k).comp (exteriorPower.map k f.toLinearMap) =
      (CliffordAlgebra.map f).toLinearMap.comp (exteriorPowerToClifford Q k) := by
  apply (b.exteriorPower k).ext
  intro S
  let e := powersetCard.orderIsoOfFin S
  let v (i : Fin k) : M := b (e i)
  have hne (i j : Fin k) (h : i ≠ j) : (e i : I) ≠ e j := fun he ↦
    h (e.injective (Subtype.ext he))
  have h₁ (i j : Fin k) (h : i ≠ j) : Q.IsOrtho (v i) (v j) := hb _ _ (hne i j h)
  have h₂ (i j : Fin k) (h : i ≠ j) : Q.IsOrtho (f (v i)) (f (v j)) := by
    have hp := h₁ i j h
    rw [QuadraticMap.isOrtho_def] at hp ⊢
    rw [← map_add, f.map_app, f.map_app, f.map_app]
    exact hp
  simp only [LinearMap.comp_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    exteriorPower.map_apply_ιMulti]
  change exteriorPowerToClifford Q k (exteriorPower.ιMulti R k (f ∘ v)) =
    CliffordAlgebra.map f (exteriorPowerToClifford Q k (exteriorPower.ιMulti R k v))
  rw [exteriorPowerToClifford_ιMulti Q v h₁, exteriorPowerToClifford_ιMulti Q (f ∘ v) h₂, map_list_prod,
    List.map_ofFn]
  simp only [Function.comp_def, CliffordAlgebra.map_apply_ι]

section Basis

variable {J E : Type*} [Fintype J] [LinearOrder J] [AddCommGroup E] [Module ℝ E]

variable (Q : QuadraticForm ℝ E) (b : Basis J ℝ E)
  (hb : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j))

/-- The Clifford basis of ordered products of the vectors in an orthogonal
basis, indexed by subsets. -/
def cliffordOrderedBasis : Basis (Finset J) ℝ (CliffordAlgebra Q) :=
  b.ExteriorAlgebra.map (CliffordAlgebra.changeFormEquiv (associated_changeForm_proof Q))

omit [Fintype J] in
theorem cliffordOrderedBasis_eq_exterior {k : ℕ} (s : Set.powersetCard J k) :
    cliffordOrderedBasis Q b s.val = exteriorPowerToClifford Q k (b.exteriorPower k s) := by
  rw [cliffordOrderedBasis, Basis.map_apply, ExteriorAlgebra.basis_eq_coe_basis b s]
  rfl

omit [Fintype J] in
include hb in
theorem cliffordOrderedBasis_apply (s : Finset J) :
    cliffordOrderedBasis Q b s =
      (List.ofFn fun i : Fin s.card ↦ CliffordAlgebra.ι Q
        (b (Set.powersetCard.orderIsoOfFin (Set.powersetCard.ofCard (s := s) rfl) i))).prod := by
  let S : Set.powersetCard J s.card := Set.powersetCard.ofCard rfl
  let e := Set.powersetCard.orderIsoOfFin S
  change cliffordOrderedBasis Q b S.val =
    (List.ofFn fun i : Fin s.card ↦ CliffordAlgebra.ι Q (b (e i))).prod
  rw [cliffordOrderedBasis_eq_exterior, exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  exact exteriorPowerToClifford_ιMulti Q _ (fun i j h ↦
    hb _ _ (fun he ↦ h (e.injective (Subtype.ext he))))

omit [Fintype J] in
include hb in
/-- Disjoint products of ordered Clifford monomials have the exterior
reordering sign. -/
theorem cliffordOrderedBasis_mul_of_disjoint {k l : ℕ} (s : powersetCard J k)
    (t : powersetCard J l) (h : Disjoint s.val t.val) :
    cliffordOrderedBasis Q b s.val * cliffordOrderedBasis Q b t.val =
      ((powersetCard.permOfDisjoint h).sign : ℤ) •
        cliffordOrderedBasis Q b (powersetCard.disjUnion h).val := by
  let L {m : ℕ} (u : powersetCard J m) : List E :=
    List.ofFn fun i : Fin m ↦ b (powersetCard.orderIsoOfFin u i)
  have hw {m : ℕ} (u : powersetCard J m) : b.ExteriorAlgebra u.val =
      ((L u).map (ExteriorAlgebra.ι ℝ)).prod := by
    rw [ExteriorAlgebra.basis_apply_powersetCard, ExteriorAlgebra.ιMulti_family,
      ExteriorAlgebra.ιMulti_apply]
    simp only [L, List.map_ofFn, Function.comp_def]
    rfl
  have ho {m : ℕ} (u : powersetCard J m) : (L u).Pairwise Q.IsOrtho := by
    apply List.pairwise_ofFn.mpr
    intro i j hij
    apply hb
    intro he
    exact hij.ne ((powersetCard.orderIsoOfFin u).injective (Subtype.ext he))
  have hl : (L s ++ L t).Pairwise Q.IsOrtho := by
    apply List.pairwise_append.mpr
    refine ⟨ho s, ho t, fun x hx y hy ↦ ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
    apply hb
    intro he
    exact Finset.disjoint_left.mp h (powersetCard.orderIsoOfFin s i).property
      (he.symm ▸ (powersetCard.orderIsoOfFin t j).property)
  let f := CliffordAlgebra.changeFormEquiv (associated_changeForm_proof Q)
  have hf {m : ℕ} (u : powersetCard J m) : cliffordOrderedBasis Q b u.val =
      ((L u).map (CliffordAlgebra.ι Q)).prod := by
    change f (b.ExteriorAlgebra u.val) = _
    rw [hw]
    exact exteriorToClifford_orthogonal_prod Q (L u) (ho u)
  have he : f (b.ExteriorAlgebra s.val * b.ExteriorAlgebra t.val) =
      cliffordOrderedBasis Q b s.val * cliffordOrderedBasis Q b t.val := by
    rw [hw, hw, hf, hf, ← List.prod_append, ← List.prod_append, ← List.map_append, ← List.map_append]
    exact exteriorToClifford_orthogonal_prod Q (L s ++ L t) hl
  rw [← he, ExteriorAlgebra.basis_mul_of_disjoint b s t h]
  change f (((powersetCard.permOfDisjoint h).sign : ℤ) •
    b.ExteriorAlgebra (powersetCard.disjUnion h).val) = _
  rw [map_zsmul]
  rfl

include hb in
theorem cliffordOrderedBasis_graded (s : Finset J) :
    cliffordOrderedBasis Q b s ∈ CliffordAlgebra.evenOdd Q (s.card : ZMod 2) := by
  rw [cliffordOrderedBasis_apply Q b hb]
  let v (i : Fin s.card) := b (Set.powersetCard.orderIsoOfFin
    (Set.powersetCard.ofCard (s := s) rfl) i)
  have h (l : List E) : (l.map (CliffordAlgebra.ι Q)).prod ∈
      CliffordAlgebra.evenOdd Q (l.length : ZMod 2) := by
    induction l with
    | nil => simpa using Submodule.one_le.mp (CliffordAlgebra.one_le_evenOdd_zero Q)
    | cons a l ih =>
      simpa only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_succ, add_comm] using
        SetLike.mul_mem_graded (CliffordAlgebra.ι_mem_evenOdd_one Q a) ih
  simpa only [List.length_ofFn, List.map_ofFn, Function.comp_def, v] using h (List.ofFn v)

include hb in
private theorem cliffordOrderedBasis_even (s : Finset J) (hs : Even s.card) :
    cliffordOrderedBasis Q b s ∈ CliffordAlgebra.even Q := by
  change cliffordOrderedBasis Q b s ∈ CliffordAlgebra.evenOdd Q 0
  simpa only [hs.natCast_zmod_two] using cliffordOrderedBasis_graded Q b hb s

omit [Fintype J] in
include hb in
theorem cliffordOrderedBasis_involute (s : Finset J) :
    CliffordAlgebra.involute (cliffordOrderedBasis Q b s) =
      (-1 : ℝ) ^ s.card • cliffordOrderedBasis Q b s := by
  rw [cliffordOrderedBasis_apply Q b hb]
  let v (i : Fin s.card) := b (Set.powersetCard.orderIsoOfFin
    (Set.powersetCard.ofCard (s := s) rfl) i)
  simpa only [List.length_ofFn, List.map_ofFn, Function.comp_def, v] using
    Langlands.ClassicalAndExceptionalGroups.involute_clifford_vector_product Q (List.ofFn v)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- The even ordered Clifford monomials are a basis of the even algebra. -/
def cliffordOrderedEvenBasis : Basis {s : Finset J // Even s.card} ℝ (CliffordAlgebra.even Q) := by
  classical
  let B := cliffordOrderedBasis Q b
  let v (s : {s : Finset J // Even s.card}) : CliffordAlgebra.even Q :=
    ⟨B s.val, cliffordOrderedBasis_even Q b hb s.val s.property⟩
  let ι₀ : CliffordAlgebra.even Q →ₗ[ℝ] CliffordAlgebra Q :=
    (CliffordAlgebra.even Q).val.toLinearMap
  have hlin : LinearIndependent ℝ v := by
    apply LinearIndependent.of_comp ι₀
    change LinearIndependent ℝ (B ∘ fun s : {s : Finset J // Even s.card} ↦ s.val)
    exact B.linearIndependent.comp _ Subtype.val_injective
  refine Basis.mk hlin ?_
  intro x _
  have hfix := CliffordAlgebra.involute_eq_of_mem_even x.property
  have hcoef (s : Finset J) (hs : ¬ Even s.card) : B.repr x.val s = 0 := by
    let l := (B.coord s).comp (CliffordAlgebra.involute (Q := Q)).toLinearMap
    have hentry (t : Finset J) : l (B t) = (-1 : ℝ) ^ t.card * (Finsupp.single t 1 : Finset J →₀ ℝ) s := by
      change B.coord s (CliffordAlgebra.involute (cliffordOrderedBasis Q b t)) = _
      rw [cliffordOrderedBasis_involute Q b hb, map_smul]
      simp only [Basis.coord_apply, B, Basis.repr_self, smul_eq_mul]
    have he : B.repr (CliffordAlgebra.involute x.val) s =
        (-1 : ℝ) ^ s.card * B.repr x.val s := by
      change l x.val = _
      calc
        _ = l (∑ t, B.repr x.val t • B t) := congrArg l (B.sum_repr x.val).symm
        _ = ∑ t, B.repr x.val t * l (B t) := by simp only [map_sum, map_smul, smul_eq_mul]
        _ = _ := by
          rw [Finset.sum_eq_single s]
          · simp [hentry, mul_comm]
          · intro t _ ht
            simp [hentry, Finsupp.single_eq_of_ne (Ne.symm ht)]
          · simp
    rw [hfix, (Nat.not_even_iff_odd.mp hs).neg_one_pow] at he
    linarith
  let u (s : Finset J) : CliffordAlgebra.even Q :=
    if hs : Even s.card then B.repr x.val s • v ⟨s, hs⟩ else 0
  have hsum : (∑ s, u s) = x := by
    apply Subtype.ext
    change ι₀ (∑ s, u s) = x.val
    calc
      _ = ∑ s, B.repr x.val s • B s := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro s _
        by_cases hs : Even s.card
        · simp only [u, dif_pos hs, map_smul]
          rfl
        · simp only [u, dif_neg hs, map_zero, hcoef s hs, zero_smul]
      _ = x.val := B.sum_repr x.val
  rw [← hsum]
  apply Submodule.sum_mem
  intro s _
  by_cases hs : Even s.card
  · simp only [u, dif_pos hs]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩)
  · simp [u, hs]

@[simp] theorem cliffordOrderedEvenBasis_val (s : {s : Finset J // Even s.card}) :
    (cliffordOrderedEvenBasis Q b hb s).val = cliffordOrderedBasis Q b s.val := by
  unfold cliffordOrderedEvenBasis
  rw [Basis.mk_apply]

end Basis

end Langlands.RealCoveringGroups
