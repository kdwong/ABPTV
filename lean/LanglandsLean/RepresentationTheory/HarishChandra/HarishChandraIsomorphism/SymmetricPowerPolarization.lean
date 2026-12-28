import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.LinearAlgebra.TensorPower.Symmetric
import Mathlib.Data.Fintype.Perm

/-!
# Polarization on integer combinations

Diagonal powers of an integer submodule containing a complex basis
span every homogeneous symmetric power.
-/

noncomputable section

open scoped TensorProduct

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- A symmetric multilinear form vanishes on a tuple if its diagonal
evaluations vanish on all integer combinations of that tuple.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem symmetricMultilinear_eq_zero_of_diagonal_integer_combinations
    {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    (B : MultilinearMap ℂ (fun _ : Fin n ↦ V) ℂ)
    (hB : ∀ (e : Equiv.Perm (Fin n)) (x : Fin n → V), B (x ∘ e) = B x)
    (x : Fin n → V)
    (hdiag : ∀ z : Fin n → ℤ, B (fun _ ↦ ∑ i, (z i : ℂ) • x i) = 0) : B x = 0 := by
  classical
  let expn (a : Fin n → Fin n) : Fin n →₀ ℕ := ∑ i, Finsupp.single (a i) 1
  let p : MvPolynomial (Fin n) ℂ := ∑ a : Fin n → Fin n,
    MvPolynomial.monomial (expn a) (B (x ∘ a))
  have hmon (a : Fin n → Fin n) (y : Fin n → ℂ) (c : ℂ) :
      MvPolynomial.eval y (MvPolynomial.monomial (expn a) c) = c * ∏ i, y (a i) := by
    unfold expn
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, add_comm (Finsupp.single _ _),
        MvPolynomial.monomial_add_single, pow_one, map_mul, MvPolynomial.eval_X, ih]
      ring
  have heval (y : Fin n → ℂ) : MvPolynomial.eval y p = B (fun _ ↦ ∑ i, y i • x i) := by
    unfold p
    rw [map_sum, B.map_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [hmon, B.map_smul_univ, smul_eq_mul, mul_comm]
    rfl
  let Z : Set ℂ := Set.range (fun m : ℤ ↦ (m : ℂ))
  have hZ : Z.Infinite := Set.infinite_range_of_injective (Int.cast_injective (α := ℂ))
  have hp : p = 0 := by
    apply MvPolynomial.funext_set (fun _ ↦ Z) (fun _ ↦ hZ)
    intro y hy
    have hmem (i : Fin n) : y i ∈ Z := hy i (Set.mem_univ i)
    choose z hz using hmem
    rw [heval, show y = fun i ↦ (z i : ℂ) from funext fun i ↦ (hz i).symm, hdiag, map_zero]
  have hsurj (a : Fin n → Fin n) (ha : expn a = expn id) : Function.Surjective a := by
    intro j
    by_contra hn
    have hzero : expn a j = 0 := by
      change Finsupp.lapply (R := ℕ) j (∑ i, Finsupp.single (a i) 1) = 0
      rw [map_sum]
      exact Finset.sum_eq_zero (fun i _ ↦ Finsupp.single_eq_of_ne (fun h ↦ hn ⟨i, h.symm⟩))
    have hone : expn id j = 1 := by
      simp [expn, Finsupp.single_apply]
    rw [ha, hone] at hzero
    exact Nat.one_ne_zero hzero
  have hterm (a : Fin n → Fin n) : (if expn a = expn id then B (x ∘ a) else 0) =
      if expn a = expn id then B x else 0 := by
    split_ifs with ha
    · let e : Equiv.Perm (Fin n) := Equiv.ofBijective a
        ⟨Finite.injective_iff_surjective.mpr (hsurj a ha), hsurj a ha⟩
      exact hB e x
    · rfl
  have hc := congrArg (MvPolynomial.coeff (expn id)) hp
  change MvPolynomial.coeff (expn id) (∑ a : Fin n → Fin n,
    MvPolynomial.monomial (expn a) (B (x ∘ a))) = 0 at hc
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hterm, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul] at hc
  have hn : (Finset.univ.filter (fun a : Fin n → Fin n ↦ expn a = expn id)).Nonempty :=
    ⟨id, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  exact (mul_eq_zero.mp hc).resolve_left (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hn))

set_option backward.isDefEq.respectTransparency false in
private theorem symmetricMultilinear_eq_zero_of_diagonal_integer_combinations_vector
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {n : ℕ}
    (B : MultilinearMap ℂ (fun _ : Fin n ↦ V) W)
    (hB : ∀ (e : Equiv.Perm (Fin n)) (x : Fin n → V), B (x ∘ e) = B x)
    (x : Fin n → V)
    (hdiag : ∀ z : Fin n → ℤ, B (fun _ ↦ ∑ i, (z i : ℂ) • x i) = 0) : B x = 0 := by
  let b := Module.Free.chooseBasis ℂ W
  apply b.repr.injective
  rw [map_zero]
  ext j
  let C := (b.coord j).compMultilinearMap B
  have hC (e : Equiv.Perm (Fin n)) (v : Fin n → V) : C (v ∘ e) = C v :=
    congrArg (b.coord j) (hB e v)
  have hd (z : Fin n → ℤ) : C (fun _ ↦ ∑ i, (z i : ℂ) • x i) = 0 := by
    change b.coord j (B (fun _ ↦ ∑ i, (z i : ℂ) • x i)) = 0
    rw [hdiag, map_zero]
  exact symmetricMultilinear_eq_zero_of_diagonal_integer_combinations C hC x hd

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- Diagonal powers of elements of an integer submodule containing a
complex basis span the full symmetric power.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem span_symmetricPower_diagonal_of_integer_submodule
    {I V : Type*} [Fintype I] [AddCommGroup V] [Module ℂ V]
    (L : Submodule ℤ V) (b : Module.Basis I ℂ V) (hb : ∀ i, b i ∈ L) (n : ℕ) :
    Submodule.span ℂ {s : Sym[ℂ]^n V | ∃ v ∈ L,
      s = SymmetricPower.tprod ℂ (fun _ : Fin n ↦ v)} = ⊤ := by
  classical
  let P : Submodule ℂ (Sym[ℂ]^n V) := Submodule.span ℂ {s | ∃ v ∈ L,
    s = SymmetricPower.tprod ℂ (fun _ : Fin n ↦ v)}
  let C := P.mkQ.compMultilinearMap (SymmetricPower.tprod ℂ (ι := Fin n) (M := V))
  have hC (e : Equiv.Perm (Fin n)) (x : Fin n → V) : C (x ∘ e) = C x :=
    congrArg P.mkQ (SymmetricPower.tprod_equiv e x)
  have htuple (x : Fin n → V) (hx : ∀ i, x i ∈ L) : C x = 0 := by
    apply symmetricMultilinear_eq_zero_of_diagonal_integer_combinations_vector C hC x
    intro z
    apply (Submodule.Quotient.mk_eq_zero P).mpr
    apply Submodule.subset_span
    refine ⟨∑ i, (z i : ℂ) • x i, ?_, rfl⟩
    apply L.sum_mem
    intro i _
    rw [Int.cast_smul_eq_zsmul]
    exact L.smul_mem (z i) (hx i)
  change P = ⊤
  rw [← SymmetricPower.span_tprod_eq_top ℂ (Fin n) V]
  apply le_antisymm
  · rw [SymmetricPower.span_tprod_eq_top]
    exact le_top
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    apply (Submodule.Quotient.mk_eq_zero P).mp
    change C x = 0
    have he : x = fun i ↦ ∑ j, b.coord j (x i) • b j := funext fun i ↦ (b.sum_repr (x i)).symm
    rw [he, C.map_sum]
    apply Finset.sum_eq_zero
    intro a _
    rw [C.map_smul_univ, htuple (fun i ↦ b (a i)) (fun i ↦ hb (a i)), smul_zero]

end Langlands.RealCoveringGroups
