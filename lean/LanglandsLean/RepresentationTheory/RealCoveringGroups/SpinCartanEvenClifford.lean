import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.CliffordVectorProducts
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.SpinNormalizerComparison
import Mathlib.LinearAlgebra.Basis.Basic

/-! # Coordinate monomials in the even Clifford algebra -/

noncomputable section

open CliffordAlgebra Module

namespace Langlands.ClassicalAndExceptionalGroups

variable {k V J : Type*} [Field k] [AddCommGroup V] [Module k V]
  [Fintype J] (Q : QuadraticForm k V) (e : Basis J k V)

/-- An ordered product of an even number of vectors from a fixed basis,
regarded as an element of the Clifford algebra. -/
private def evenCoordinateMonomial (l : {l : List J // Even l.length}) :
    CliffordAlgebra Q :=
  (l.val.map (fun i ↦ CliffordAlgebra.ι Q (e i))).prod

/-- The even Clifford algebra is spanned by even coordinate monomials. -/
theorem span_evenCoordinateMonomials_eq_even :
    Submodule.span k (Set.range (evenCoordinateMonomial Q e)) = (CliffordAlgebra.even Q).toSubmodule :=
  by
    classical
    let P := Submodule.span k (Set.range (evenCoordinateMonomial Q e))
    have hstable (i j : J) {x : CliffordAlgebra Q} (hx : x ∈ P) :
        CliffordAlgebra.ι Q (e i) * CliffordAlgebra.ι Q (e j) * x ∈ P := by
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨⟨l, hl⟩, rfl⟩ := hy
        apply Submodule.subset_span
        have hlen : Even (i :: j :: l).length := by
          obtain ⟨r, hr⟩ := hl
          exact ⟨r + 1, by simp only [List.length_cons]; omega⟩
        exact ⟨⟨i :: j :: l, hlen⟩, by simp [evenCoordinateMonomial, mul_assoc]⟩
      | zero => simp
      | add x y hx hy h₁ h₂ =>
        rw [mul_add]
        exact P.add_mem h₁ h₂
      | smul a x hx h =>
        rw [Algebra.mul_smul_comm]
        exact P.smul_mem a h
    have hpair (u v : V) {x : CliffordAlgebra Q} (hx : x ∈ P) :
        CliffordAlgebra.ι Q u * CliffordAlgebra.ι Q v * x ∈ P := by
      have hu : CliffordAlgebra.ι Q u =
          ∑ i : J, e.repr u i • CliffordAlgebra.ι Q (e i) := by
        conv_lhs => rw [← e.sum_repr u]
        simp only [map_sum, map_smul]
      have hv : CliffordAlgebra.ι Q v =
          ∑ j : J, e.repr v j • CliffordAlgebra.ι Q (e j) := by
        conv_lhs => rw [← e.sum_repr v]
        simp only [map_sum, map_smul]
      rw [hu, hv]
      simp only [Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
      exact Submodule.sum_mem _ fun j _ ↦ P.smul_mem _
        (Submodule.sum_mem _ fun i _ ↦ P.smul_mem _ (hstable i j hx))
    apply le_antisymm
    · refine Submodule.span_le.mpr ?_
      rintro x ⟨⟨l, hl⟩, rfl⟩
      change evenCoordinateMonomial Q e ⟨l, hl⟩ ∈ CliffordAlgebra.evenOdd Q 0
      have hgrade (s : List J) :
          (s.map (fun i ↦ CliffordAlgebra.ι Q (e i))).prod ∈
            CliffordAlgebra.evenOdd Q (s.length : ZMod 2) := by
        induction s with
        | nil =>
          simpa using Submodule.one_le.mp (CliffordAlgebra.one_le_evenOdd_zero Q)
        | cons a t ih =>
          simpa only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_succ, add_comm]
            using SetLike.mul_mem_graded (CliffordAlgebra.ι_mem_evenOdd_one Q (e a)) ih
      simpa only [evenCoordinateMonomial, hl.natCast_zmod_two] using hgrade l
    · intro x hx
      change x ∈ CliffordAlgebra.evenOdd Q 0 at hx
      refine CliffordAlgebra.even_induction Q (motive := fun y _ ↦ y ∈ P) ?_ ?_ ?_ x hx
      · intro a
        have h1 : (1 : CliffordAlgebra Q) ∈ P :=
          Submodule.subset_span ⟨⟨[], ⟨0, rfl⟩⟩, rfl⟩
        rw [Algebra.algebraMap_eq_smul_one]
        exact P.smul_mem a h1
      · exact fun _ _ _ _ h₁ h₂ ↦ P.add_mem h₁ h₂
      · exact fun u v _ _ hy ↦ hpair u v hy

variable [Invertible (2 : k)]

/-- Products of an even number of vectors of an orthonormal basis lie in
the spin group and span the even Clifford algebra. -/
theorem span_evenCoordinateSpinProducts (hQ : ∀ i, Q (e i) = 1) :
    Submodule.span k
      {x : CliffordAlgebra Q | x ∈ spinGroup Q ∧
        ∃ l : List J, Even l.length ∧ x = (l.map (fun i ↦ CliffordAlgebra.ι Q (e i))).prod} =
      (CliffordAlgebra.even Q).toSubmodule := by
  have hset :
      {x : CliffordAlgebra Q | x ∈ spinGroup Q ∧
        ∃ l : List J, Even l.length ∧ x = (l.map (fun i ↦ CliffordAlgebra.ι Q (e i))).prod} =
      Set.range (evenCoordinateMonomial Q e) := by
    ext x
    constructor
    · rintro ⟨_, l, hl, hx⟩
      exact ⟨⟨l, hl⟩, hx.symm⟩
    · rintro ⟨⟨l, hl⟩, rfl⟩
      refine ⟨?_, l, hl, rfl⟩
      change (l.map ((CliffordAlgebra.ι Q : V → CliffordAlgebra Q) ∘ e)).prod ∈ spinGroup Q
      rw [← List.map_map (f := e) (g := CliffordAlgebra.ι Q)]
      apply vector_product_mem_spinGroup Q (l.map e)
      · rintro v hv
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
        exact (hQ i).trans_ne one_ne_zero
      · simpa only [List.length_map] using hl
      · clear hl
        induction l with
        | nil => rfl
        | cons i l ih =>
          simp only [List.map_cons, List.prod_cons, hQ, one_mul, ih]
  rw [hset, span_evenCoordinateMonomials_eq_even]

omit [Fintype J] [Invertible (2 : k)] in
/-- A coordinate vector anticommutes with each of the distinct coordinate
vectors in a Clifford monomial. The accumulated sign is the parity of
the monomial degree. -/
theorem cliffordCoordinate_mul_prod_of_notMem
    (horth : ∀ i j, i ≠ j → Q.IsOrtho (e i) (e j)) (i : J)
    (l : List J) (hi : i ∉ l) :
    CliffordAlgebra.ι Q (e i) * (l.map (fun j ↦ CliffordAlgebra.ι Q (e j))).prod =
      (-1 : k) ^ l.length •
        ((l.map (fun j ↦ CliffordAlgebra.ι Q (e j))).prod * CliffordAlgebra.ι Q (e i)) := by
  induction l with
  | nil => simp
  | cons j l ih =>
    have hne : i ≠ j := fun h ↦ hi (List.mem_cons.mpr (Or.inl h))
    have hi' : i ∉ l := fun h ↦ hi (List.mem_cons.mpr (Or.inr h))
    let X := CliffordAlgebra.ι Q (e i)
    let Y := CliffordAlgebra.ι Q (e j)
    let P := (l.map (fun j ↦ CliffordAlgebra.ι Q (e j))).prod
    have hXY : X * Y = -(Y * X) := CliffordAlgebra.ι_mul_ι_comm_of_isOrtho (horth _ _ hne)
    change X * (Y * P) = (-1 : k) ^ (l.length + 1) • (Y * P * X)
    calc
      X * (Y * P) = -(Y * (X * P)) := by rw [← mul_assoc, hXY, neg_mul, mul_assoc]
      _ = -(Y * ((-1 : k) ^ l.length • (P * X))) := by rw [show X * P = _ from ih hi']
      _ = (-1 : k) ^ (l.length + 1) • (Y * P * X) := by
        rw [Algebra.mul_smul_comm, ← neg_smul, pow_succ', neg_one_mul, mul_assoc]

omit [Fintype J] [Invertible (2 : k)] in
/-- Multiplication by a coordinate contained in an orthogonal monomial
commutes up to the sign of the number of other coordinates. -/
theorem cliffordCoordinate_mul_prod_of_mem
    (horth : ∀ i j, i ≠ j → Q.IsOrtho (e i) (e j)) (i : J)
    (l : List J) (hl : l.Nodup) (hi : i ∈ l) :
    CliffordAlgebra.ι Q (e i) * (l.map (fun j ↦ CliffordAlgebra.ι Q (e j))).prod =
      (-1 : k) ^ (l.length - 1) •
        ((l.map (fun j ↦ CliffordAlgebra.ι Q (e j))).prod * CliffordAlgebra.ι Q (e i)) := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    obtain ⟨hj, hl⟩ := List.nodup_cons.mp hl
    let X := CliffordAlgebra.ι Q (e i)
    let Y := CliffordAlgebra.ι Q (e j)
    let P := (l.map (fun j ↦ CliffordAlgebra.ι Q (e j))).prod
    change X * (Y * P) = (-1 : k) ^ l.length • (Y * P * X)
    by_cases h : i = j
    · subst j
      change X * (X * P) = (-1 : k) ^ l.length • (X * P * X)
      calc
        X * (X * P) = X * ((-1 : k) ^ l.length • (P * X)) :=
          congrArg (fun a ↦ X * a) (cliffordCoordinate_mul_prod_of_notMem Q e horth i l hj)
        _ = (-1 : k) ^ l.length • (X * P * X) := by
          rw [Algebra.mul_smul_comm, mul_assoc]
    · have hi' := (List.mem_cons.mp hi).resolve_left h
      have hlen : l.length = (l.length - 1) + 1 :=
        (Nat.sub_add_cancel (List.length_pos_of_mem hi')).symm
      have hXY : X * Y = -(Y * X) := CliffordAlgebra.ι_mul_ι_comm_of_isOrtho (horth _ _ h)
      calc
        X * (Y * P) = -(Y * (X * P)) := by rw [← mul_assoc, hXY, neg_mul, mul_assoc]
        _ = -(Y * ((-1 : k) ^ (l.length - 1) • (P * X))) := by rw [show X * P = _ from ih hl hi']
        _ = (-1 : k) ^ l.length • (Y * P * X) := by
          rw [Algebra.mul_smul_comm, ← neg_smul, mul_assoc]
          congr 1
          conv_rhs => rw [hlen, pow_succ', neg_one_mul]

omit [Fintype J] [Invertible (2 : k)] in
/-- In even dimension, the Clifford volume element commutes with each
even coordinate monomial and anticommutes with each odd one. -/
theorem cliffordVolume_mul_coordinateProd
    (horth : ∀ i j, i ≠ j → Q.IsOrtho (e i) (e j))
    (v : List J) (hv : v.Nodup) (huniv : ∀ i, i ∈ v) (heven : Even v.length)
    (l : List J) :
    let prod (s : List J) := (s.map (fun j ↦ CliffordAlgebra.ι Q (e j))).prod
    prod v * prod l = (-1 : k) ^ l.length • (prod l * prod v) := by
  intro prod
  have hcoord (i : J) : prod v * CliffordAlgebra.ι Q (e i) =
      -(CliffordAlgebra.ι Q (e i) * prod v) := by
    have hpos : 0 < v.length := List.length_pos_of_mem (huniv i)
    have hodd : Odd (v.length - 1) := by
      obtain ⟨m, hm⟩ := heven
      exact ⟨m - 1, by omega⟩
    have he : CliffordAlgebra.ι Q (e i) * prod v =
        (-1 : k) ^ (v.length - 1) • (prod v * CliffordAlgebra.ι Q (e i)) :=
      cliffordCoordinate_mul_prod_of_mem Q e horth i v hv (huniv i)
    rw [hodd.neg_one_pow, neg_one_smul] at he
    simpa only [neg_neg] using (congrArg Neg.neg he).symm
  induction l with
  | nil => simp [prod]
  | cons i l ih =>
    let X := CliffordAlgebra.ι Q (e i)
    let P := prod l
    let ω := prod v
    change ω * (X * P) = (-1 : k) ^ (l.length + 1) • (X * P * ω)
    calc
      ω * (X * P) = -(X * (ω * P)) := by
        rw [← mul_assoc, show ω * X = -(X * ω) from hcoord i, neg_mul, mul_assoc]
      _ = -(X * ((-1 : k) ^ l.length • (P * ω))) := by rw [show ω * P = _ from ih]
      _ = (-1 : k) ^ (l.length + 1) • (X * P * ω) := by
        rw [Algebra.mul_smul_comm, ← neg_smul, pow_succ', neg_one_mul, mul_assoc]

omit [Invertible (2 : k)] in
/-- The volume element in even dimension is central in the even
Clifford algebra. -/
theorem cliffordVolume_commute_even
    (horth : ∀ i j, i ≠ j → Q.IsOrtho (e i) (e j))
    (v : List J) (hv : v.Nodup) (huniv : ∀ i, i ∈ v) (heven : Even v.length)
    (x : CliffordAlgebra Q) (hx : x ∈ CliffordAlgebra.even Q) :
    Commute (v.map (fun j ↦ CliffordAlgebra.ι Q (e j))).prod x := by
  let ω := (v.map (fun j ↦ CliffordAlgebra.ι Q (e j))).prod
  have hs : x ∈ Submodule.span k (Set.range (evenCoordinateMonomial Q e)) := by
    rw [span_evenCoordinateMonomials_eq_even]
    exact hx
  change ω * x = x * ω
  clear hx
  induction hs using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨l, hl⟩, rfl⟩ := hy
    have h := cliffordVolume_mul_coordinateProd Q e horth v hv huniv heven l
    simpa only [evenCoordinateMonomial, hl.neg_one_pow, one_smul, ω] using h
  | zero => rw [mul_zero, zero_mul]
  | add y z hy hz ihy ihz => rw [mul_add, add_mul, ihy, ihz]
  | smul a y hy ih => rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ih]

section Chirality

variable {A : Type*} [Ring A] [Algebra k A]

omit [Invertible (2 : k)] in
/-- If a Clifford element has parity sign η with respect to the volume
element, its component from the ε-eigenspace to the γ-eigenspace
vanishes unless γ = ηε. The idempotents are represented by p and q. -/
theorem chirality_component_eq_zero
    (ω c p q : A) (ε γ η : k)
    (hp : ω * p = ε • p) (hq : ω * q = γ • q)
    (hcomm : Commute ω q) (hc : ω * c = η • (c * ω))
    (h : γ ≠ η * ε) : q * c * p = 0 := by
  have h₁ : ω * (q * c * p) = γ • (q * c * p) := by
    rw [← mul_assoc, ← mul_assoc, hq, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc]
  have h₂ : ω * (q * c * p) = (η * ε) • (q * c * p) := by
    rw [← mul_assoc ω, ← mul_assoc ω, hcomm.eq, mul_assoc q ω,
      hc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    simp only [mul_assoc, hp, Algebra.mul_smul_comm, smul_smul]
  have hz : (γ - η * ε) • (q * c * p) = 0 := by
    rw [sub_smul, ← h₁, ← h₂, sub_self]
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr h)

end Chirality

section VectorAction

variable {U I : Type*} [AddCommGroup U] [Module ℝ U] [DecidableEq I]
  (P : QuadraticForm ℝ U) (b : Basis I ℝ U)

/-- An even spin product of distinct orthogonal coordinate vectors acts
on the original quadratic space by reversing exactly those coordinates
that occur in the product. -/
theorem spinVectorAction_of_evenCoordinateMonomial
    (horth : ∀ i j, i ≠ j → P.IsOrtho (b i) (b j))
    (l : List I) (hn : l.Nodup) (he : Even l.length)
    (x : spinGroup P)
    (hx : (x : CliffordAlgebra P) = (l.map (fun i ↦ CliffordAlgebra.ι P (b i))).prod)
    (i : I) :
    (spinVectorAction P x : Module.End ℝ U) (b i) =
      (if i ∈ l then (-1 : ℝ) else 1) • b i := by
  let c : ℝ := if i ∈ l then -1 else 1
  let v := CliffordAlgebra.ι P (b i)
  have hc : c * c = 1 := by by_cases h : i ∈ l <;> simp [c, h]
  have h₀ : v * (x : CliffordAlgebra P) = c • ((x : CliffordAlgebra P) * v) := by
    by_cases hl : i ∈ l
    · have hpos : 0 < l.length := List.length_pos_of_mem hl
      have ho : Odd (l.length - 1) := by
        obtain ⟨s, hs⟩ := he
        exact ⟨s - 1, by omega⟩
      rw [hx, show c = -1 from if_pos hl, ← ho.neg_one_pow]
      exact cliffordCoordinate_mul_prod_of_mem P b horth i l hn hl
    · rw [hx, show c = 1 from if_neg hl, ← he.neg_one_pow]
      exact cliffordCoordinate_mul_prod_of_notMem P b horth i l hl
  have h₁ : (x : CliffordAlgebra P) * v = c • (v * (x : CliffordAlgebra P)) := by
    calc
      (x : CliffordAlgebra P) * v = c • (c • ((x : CliffordAlgebra P) * v)) := by
        rw [smul_smul, hc, one_smul]
      _ = c • (v * (x : CliffordAlgebra P)) := congrArg (fun u ↦ c • u) h₀.symm
  have hinv : (x : CliffordAlgebra P) * (x⁻¹ : spinGroup P) = 1 :=
    congrArg Subtype.val (mul_inv_cancel x)
  apply clifford_ι_injective P
  rw [ι_spinVectorAction]
  change ((x : CliffordAlgebra P) * v) * (x⁻¹ : spinGroup P) = CliffordAlgebra.ι P (c • b i)
  rw [h₁, Algebra.smul_mul_assoc, mul_assoc, hinv, mul_one, map_smul]

/-- The diagonal sign action with an even number of reversed coordinates
has a spin lift given by the corresponding coordinate product. Every
other spin lift has the same Clifford value up to the scalar sign. -/
theorem exists_spinLift_coordinateSigns
    [Nontrivial U] [FiniteDimensional ℝ U]
    (hP : P.Nondegenerate) (q : ℝ) (hq : q = 1 ∨ q = -1)
    (hval : ∀ i, P (b i) = q)
    (horth : ∀ i j, i ≠ j → P.IsOrtho (b i) (b j))
    (l : List I) (hn : l.Nodup) (he : Even l.length) :
    let sign (i : I) : ℝ := if i ∈ l then -1 else 1
    ∃ x : spinGroup P,
      (x : CliffordAlgebra P) = (l.map (fun i ↦ CliffordAlgebra.ι P (b i))).prod ∧
      (∀ i, (spinVectorAction P x : Module.End ℝ U) (b i) = sign i • b i) ∧
      ∀ y : spinGroup P, (∀ i, (spinVectorAction P y : Module.End ℝ U) (b i) = sign i • b i) →
        (y : CliffordAlgebra P) = x ∨ (y : CliffordAlgebra P) = -(x : CliffordAlgebra P) := by
  intro sign
  let : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  let monomial := (l.map (fun i ↦ CliffordAlgebra.ι P (b i))).prod
  have hmem : monomial ∈ spinGroup P := by
    change (l.map ((CliffordAlgebra.ι P : U → CliffordAlgebra P) ∘ b)).prod ∈ spinGroup P
    rw [← List.map_map (f := b) (g := CliffordAlgebra.ι P)]
    apply vector_product_mem_spinGroup P (l.map b)
    · intro u hu
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
      rw [hval]
      rcases hq with h | h <;> rw [h] <;> norm_num
    · simpa using he
    · have hprod : ((l.map b).map P).prod = q ^ l.length := by
        clear he hn
        induction l with
        | nil => simp
        | cons i t ih => simp only [List.map_cons, List.prod_cons, hval, ih,
            List.length_cons, pow_succ']
      rw [hprod]
      rcases hq with h | h
      · rw [h, one_pow]
      · rw [h, he.neg_one_pow]
  let x : spinGroup P := ⟨monomial, hmem⟩
  have haction (i : I) : (spinVectorAction P x : Module.End ℝ U) (b i) = sign i • b i :=
    spinVectorAction_of_evenCoordinateMonomial P b horth l hn he x rfl i
  refine ⟨x, rfl, haction, fun y hy ↦ ?_⟩
  have heq : spinVectorAction P y = spinVectorAction P x := by
    apply Units.ext
    apply b.ext
    exact fun i ↦ (hy i).trans (haction i).symm
  let z := y * x⁻¹
  have hz : spinVectorAction P z = 1 := by
    dsimp only [z]
    rw [map_mul, map_inv, heq, mul_inv_cancel]
  have hzx : z * x = y := inv_mul_cancel_right y x
  have heq' : (y : CliffordAlgebra P) = (z : CliffordAlgebra P) * (x : CliffordAlgebra P) :=
    (congrArg Subtype.val hzx).symm
  rcases coe_eq_one_or_neg_one_of_spinVectorAction_eq_one P hP z hz with h | h
  · exact Or.inl (by rw [heq', h, one_mul])
  · exact Or.inr (by rw [heq', h, neg_one_mul])

end VectorAction

end Langlands.ClassicalAndExceptionalGroups
