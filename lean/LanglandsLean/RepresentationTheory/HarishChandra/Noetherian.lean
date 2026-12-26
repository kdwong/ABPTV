import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basis

/-! # The ascending chain condition for left ideals of the enveloping algebra -/

noncomputable section

namespace Langlands.HarishChandra

open TauCeti.UniversalEnvelopingAlgebra MvPolynomial

variable {g ι : Type*} [LieRing g] [LieAlgebra ℂ g] [LinearOrder ι]
  (b : Module.Basis ι ℂ g)

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "F" => pbwFiltration ℂ g
local notation "D" => pbwFiltrationPrevious ℂ g
local notation "L" => UniversalEnvelopingAlgebra.ι ℂ
local notation "H" => homogeneousComponent (σ := ι) (R := ℂ)

private theorem pbw_left (i : ι) (d : ι →₀ ℕ) :
    L (b i) * b.pbwBasis d - b.pbwBasis (Finsupp.single i 1 + d) ∈ F d.degree := by
  let w := d.toMultiset.sort (· ≤ ·)
  have h : (i :: w).Perm ((Finsupp.single i 1 + d).toMultiset.sort (· ≤ ·)) := by
    apply Multiset.coe_eq_coe.mp
    change i ::ₘ (↑w : Multiset ι) = _
    simp [w, Finsupp.toMultiset_add, Finsupp.toMultiset_single, Multiset.singleton_add]
  simpa only [Module.Basis.pbwBasis_apply, w, pbwMonomial_cons, List.length_cons,
    pbwFiltrationPrevious_succ, Multiset.length_sort, Finsupp.card_toMultiset_eq_degree] using
    pbwMonomial_sub_pbwMonomial_mem_pbwFiltrationPrevious_of_perm ℂ g b h

private theorem pbw_piece (d : ι →₀ ℕ) (c : ℂ) (n : ℕ) :
    b.pbwEquiv.symm (H n (monomial d c)) = if n = d.degree then c • b.pbwBasis d else 0 := by
  rw [homogeneousComponent_of_mem (isHomogeneous_monomial c (rfl : d.degree = _))]
  split
  · rw [show monomial d c = c • (monomial d 1 : MvPolynomial ι ℂ) by
      rw [smul_monomial, smul_eq_mul, mul_one], map_smul, b.pbwEquiv_symm_monomial]
  · exact map_zero _

private theorem pbw_mul_X (i : ι) (p : MvPolynomial ι ℂ) (n : ℕ) :
    L (b i) * b.pbwEquiv.symm (H n p) - b.pbwEquiv.symm (H (n+1) (X i * p)) ∈ F n := by
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [X, monomial_mul, one_mul, pbw_piece, pbw_piece, map_add, Finsupp.degree_single,
      Nat.add_comm 1]
    simp only [Nat.succ_inj]
    split
    · next h =>
      subst n
      rw [mul_smul_comm, ← smul_sub]
      exact Submodule.smul_mem _ c (pbw_left b i d)
    · simp
  | add p q hp hq =>
    rw [mul_add, map_add, map_add, map_add, map_add, mul_add, add_sub_add_comm]
    exact Submodule.add_mem _ hp hq

private theorem pbw_remainder {n : ℕ} {u : U} (hu : u ∈ F n) :
    u - b.pbwEquiv.symm (H n (b.pbwEquiv u)) ∈ D n := by
  rw [← b.span_image_pbwBasis_eq_pbwFiltration n] at hu
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨d, hd, rfl⟩ := hx
    change d.degree ≤ n at hd
    rw [Module.Basis.pbwEquiv_apply, Module.Basis.pbwEval_pbwBasis, pbw_piece]
    split
    · simp
    · next h =>
      rw [sub_zero]
      cases n with
      | zero => omega
      | succ n =>
        rw [pbwFiltrationPrevious_succ, ← b.span_image_pbwBasis_eq_pbwFiltration]
        exact Submodule.subset_span ⟨d, show d.degree ≤ n by omega, rfl⟩
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, map_add, map_add, add_sub_add_comm]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [map_smul, map_smul, map_smul, ← smul_sub]
    exact Submodule.smul_mem _ c hx

/-- The degree-$n$ component of each polynomial in this ideal lifts to a member
of the given left ideal modulo terms of lower degree. -/
private def symbolIdeal (I : Ideal U) : Ideal (MvPolynomial ι ℂ) where
  carrier := {p | ∀ n, ∃ u ∈ I, u - b.pbwEquiv.symm (H n p) ∈ D n}
  zero_mem' n := ⟨0, I.zero_mem, by simp⟩
  add_mem' := by
    intro p q hp hq n
    obtain ⟨x, hx, ex⟩ := hp n
    obtain ⟨y, hy, ey⟩ := hq n
    refine ⟨x+y, I.add_mem hx hy, ?_⟩
    rw [map_add, map_add, add_sub_add_comm]
    exact Submodule.add_mem _ ex ey
  smul_mem' := by
    intro r p hp
    change ∀ n, ∃ u ∈ I, u - b.pbwEquiv.symm (H n (r * p)) ∈ D n
    induction r using MvPolynomial.induction_on with
    | C c =>
      intro n
      obtain ⟨u, hu, e⟩ := hp n
      refine ⟨c • u, (I.restrictScalars ℂ).smul_mem c hu, ?_⟩
      rw [← smul_eq_C_mul, map_smul, map_smul, ← smul_sub]
      exact Submodule.smul_mem _ c e
    | add r s hr hs =>
      intro n
      obtain ⟨x, hx, ex⟩ := hr n
      obtain ⟨y, hy, ey⟩ := hs n
      refine ⟨x+y, I.add_mem hx hy, ?_⟩
      rw [add_mul, map_add, map_add, add_sub_add_comm]
      exact Submodule.add_mem _ ex ey
    | mul_X r i hr =>
      rintro (_|n)
      · refine ⟨0, I.zero_mem, ?_⟩
        rw [mul_comm r, mul_assoc]
        simp [homogeneousComponent_zero, ← constantCoeff_eq]
      obtain ⟨x, hx, ex⟩ := hr n
      refine ⟨L (b i) * x, I.mul_mem_left _ hx, ?_⟩
      rw [mul_comm r, mul_assoc, pbwFiltrationPrevious_succ,
        ← sub_add_sub_cancel _ (L (b i) * b.pbwEquiv.symm (H n (r*p))), ← mul_sub]
      apply Submodule.add_mem _ _ (pbw_mul_X b i _ n)
      have h := mul_mem_pbwFiltrationPrevious_right ℂ g (ι_mem_pbwFiltration_one ℂ g (b i)) ex
      rwa [Nat.add_comm, pbwFiltrationPrevious_succ] at h

private theorem symbol_strict : StrictMono (symbolIdeal b) := by
  intro I J hij
  refine lt_of_le_of_ne (fun p hp n ↦ ?_) (fun he ↦ hij.not_ge ?_)
  · obtain ⟨u, h, e⟩ := hp n
    exact ⟨u, hij.le h, e⟩
  intro u hu
  obtain ⟨n, hn⟩ := exists_mem_pbwFiltration ℂ g u
  induction n using Nat.strong_induction_on generalizing u with
  | h n ih =>
    have hp : H n (b.pbwEquiv u) ∈ symbolIdeal b J := by
      intro k
      rw [homogeneousComponent_of_mem (homogeneousComponent_mem _ _)]
      split
      · next h => subst k; exact ⟨u, hu, pbw_remainder b hn⟩
      · exact ⟨0, J.zero_mem, by simp⟩
    rw [← he] at hp
    obtain ⟨v, hv, ev⟩ := hp n
    rw [homogeneousComponent_eq_self (homogeneousComponent_isHomogeneous _ _)] at ev
    have e := Submodule.sub_mem _ (pbw_remainder b hn) ev
    rw [sub_sub_sub_cancel_right] at e
    rw [← sub_add_cancel u v]
    apply I.add_mem _ hv
    cases n with
    | zero =>
      rw [pbwFiltrationPrevious_zero, Submodule.mem_bot] at e
      rw [e]
      exact I.zero_mem
    | succ n =>
      rw [pbwFiltrationPrevious_succ] at e
      exact ih n (Nat.lt_succ_self _) (J.sub_mem hu (hij.le hv)) e

/-- The enveloping algebra of a finite-dimensional complex Lie algebra is
left Noetherian.

Blueprint: harish_chandra.serre
-/
theorem enveloping_noetherian (g : Type*) [LieRing g] [LieAlgebra ℂ g]
    [FiniteDimensional ℂ g] : IsNoetherianRing (UniversalEnvelopingAlgebra ℂ g) := by
  let e := Module.finBasis ℂ g
  have h := symbol_strict e
  rw [isNoetherianRing_iff, isNoetherian_iff]
  have hw : WellFounded ((· > ·) : Ideal (MvPolynomial (Fin (Module.finrank ℂ g)) ℂ) →
      _ → Prop) := wellFounded_gt
  exact Subrelation.wf (fun hlt ↦ h hlt) (InvImage.wf (symbolIdeal e) hw)

end Langlands.HarishChandra
