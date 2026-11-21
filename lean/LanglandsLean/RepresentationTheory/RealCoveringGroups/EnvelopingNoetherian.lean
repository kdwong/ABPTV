import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basis

/-!
# Noetherianity of the enveloping algebra

The homogeneous leading terms of a left ideal form an ideal in the
commutative polynomial algebra. For comparable left ideals, equality of
their leading ideals implies equality by induction on the degree of an
element. Thus the ascending chain condition follows from that of the
polynomial algebra.

Home node: `unitary_shimura.distinguished_factor`.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

open Module MvPolynomial

private theorem homogeneousComponent_succ_X_mul
    {R ι : Type*} [CommRing R] (n : ℕ) (i : ι) (p : MvPolynomial ι R) :
    homogeneousComponent (n + 1) (X i * p) = X i * homogeneousComponent n p := by
  induction p using MvPolynomial.induction_on' with
  | monomial d r =>
    have h (m : ι →₀ ℕ) (k : ℕ) :
        homogeneousComponent k (monomial m r) =
          if k = m.degree then monomial m r else 0 :=
      homogeneousComponent_of_mem (isHomogeneous_monomial r rfl)
    simp only [X, monomial_mul, one_mul, h, map_add, Finsupp.degree_single]
    simp only [add_comm 1, Nat.add_right_cancel_iff]
    split_ifs <;> simp [monomial_mul]
  | add p q hp hq => rw [mul_add, map_add, hp, hq, map_add, mul_add]

private theorem eq_zero_or_totalDegree_lt_of_homogeneousComponent_eq_zero
    {R ι : Type*} [CommRing R] {n : ℕ} {p : MvPolynomial ι R}
    (hdeg : p.totalDegree ≤ n) (h : homogeneousComponent n p = 0) :
    p = 0 ∨ p.totalDegree < n := by
  classical
  by_cases hp : p = 0
  · exact Or.inl hp
  right
  by_contra! hn
  have htotal : p.totalDegree = n := le_antisymm hdeg hn
  obtain ⟨d, hd, he⟩ :=
    Finset.exists_mem_eq_sup p.support (support_nonempty.mpr hp)
      (fun d : ι →₀ ℕ ↦ d.degree)
  have hdn : d.degree = n := he.symm.trans htotal
  have hz := congrArg (coeff d) h
  rw [coeff_homogeneousComponent, if_pos hdn, coeff_zero] at hz
  exact (mem_support_iff.mp hd) hz

section Basis

variable {R L ι : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [LinearOrder ι] (b : Basis ι R L)

local notation "U" => UniversalEnvelopingAlgebra R L
local notation "P" => MvPolynomial ι R

private theorem homogeneousComponent_pbwEval_ι_mul
    {n : ℕ} {a : U} (ha : b.pbwEval a ∈ restrictTotalDegree ι R n) (i : ι) :
    homogeneousComponent (n + 1) (b.pbwEval (UniversalEnvelopingAlgebra.ι R (b i) * a)) =
      X i * homogeneousComponent n (b.pbwEval a) := by
  have he := b.pbwPolynomialRep_sub_mul_mem_restrictTotalDegree (b i) ha
  rw [b.constr_basis] at he
  have hz := homogeneousComponent_eq_zero (n + 1) _
    (Nat.lt_succ_of_le ((mem_restrictTotalDegree _ _ _).mp he))
  rw [map_sub] at hz
  rw [b.pbwEval_ι_mul, ← homogeneousComponent_succ_X_mul]
  exact sub_eq_zero.mp hz

private def leadingIdeal (J : Ideal U) : Ideal P := by
  classical
  let lifts (p : P) : Prop :=
    ∀ n : ℕ, ∃ a ∈ J, b.pbwEval a ∈ restrictTotalDegree ι R n ∧
      homogeneousComponent n (b.pbwEval a) = homogeneousComponent n p
  have hzero : lifts 0 := fun n ↦ ⟨0, J.zero_mem, by simp, by simp⟩
  have hadd {p q : P} (hp : lifts p) (hq : lifts q) : lifts (p + q) := by
    intro n
    obtain ⟨a, ha, hab, hae⟩ := hp n
    obtain ⟨c, hc, hcb, hce⟩ := hq n
    refine ⟨a + c, J.add_mem ha hc, ?_, ?_⟩
    · simpa only [map_add] using (restrictTotalDegree ι R n).add_mem hab hcb
    · simp only [map_add, hae, hce]
  have hC (r : R) {p : P} (hp : lifts p) : lifts (C r * p) := by
    intro n
    obtain ⟨a, ha, hab, hae⟩ := hp n
    refine ⟨r • a, ?_, ?_, ?_⟩
    · rw [Algebra.smul_def]
      exact J.mul_mem_left _ ha
    · simpa only [map_smul] using (restrictTotalDegree ι R n).smul_mem r hab
    · rw [map_smul, map_smul, hae, smul_eq_C_mul, homogeneousComponent_C_mul]
  have hX (i : ι) {p : P} (hp : lifts p) : lifts (X i * p) := by
    intro n
    cases n with
    | zero =>
      refine ⟨0, J.zero_mem, by simp, ?_⟩
      simp [← constantCoeff_eq]
    | succ n =>
      obtain ⟨a, ha, hab, hae⟩ := hp n
      refine ⟨UniversalEnvelopingAlgebra.ι R (b i) * a, J.mul_mem_left _ ha, ?_, ?_⟩
      · rw [b.pbwEval_ι_mul]
        exact b.pbwPolynomialRep_mem_restrictTotalDegree (b i) hab
      · rw [homogeneousComponent_pbwEval_ι_mul b hab, homogeneousComponent_succ_X_mul, hae]
  have hmul (q : P) {p : P} (hp : lifts p) : lifts (q * p) := by
    induction q using MvPolynomial.induction_on with
    | C r => exact hC r hp
    | add q r hq hr => rw [add_mul]; exact hadd hq hr
    | mul_X q i hq => rw [mul_comm q (X i), mul_assoc]; exact hX i hq
  exact
    { carrier := {p | lifts p}
      zero_mem' := hzero
      add_mem' := hadd
      smul_mem' := hmul }

private theorem leadingIdeal_mono : Monotone (leadingIdeal b) := by
  intro I J hIJ p hp n
  obtain ⟨a, ha, hab, he⟩ := hp n
  exact ⟨a, hIJ ha, hab, he⟩

private theorem homogeneousComponent_mem_leadingIdeal
    {J : Ideal U} {a : U} (ha : a ∈ J) {n : ℕ}
    (hab : b.pbwEval a ∈ restrictTotalDegree ι R n) :
    homogeneousComponent n (b.pbwEval a) ∈ leadingIdeal b J := by
  intro m
  by_cases h : m = n
  · subst m
    refine ⟨a, ha, hab, ?_⟩
    exact (homogeneousComponent_eq_self (homogeneousComponent_isHomogeneous n _)).symm
  · refine ⟨0, J.zero_mem, by simp, ?_⟩
    rw [homogeneousComponent_of_mem (homogeneousComponent_mem n _), if_neg h, map_zero, map_zero]

private theorem le_of_leadingIdeal_le {I J : Ideal U} (hJI : J ≤ I)
    (h : leadingIdeal b I ≤ leadingIdeal b J) : I ≤ J := by
  have step (n : ℕ) (a : U) (ha : a ∈ I)
      (hab : b.pbwEval a ∈ restrictTotalDegree ι R n) : a ∈ J := by
    induction n using Nat.strong_induction_on generalizing a with
    | h n ih =>
      have hm := h (homogeneousComponent_mem_leadingIdeal b ha hab)
      obtain ⟨c, hc, hcb, he⟩ := hm n
      rw [homogeneousComponent_eq_self (homogeneousComponent_isHomogeneous n _)] at he
      have hd : b.pbwEval (a - c) ∈ restrictTotalDegree ι R n := by
        simpa only [map_sub] using (restrictTotalDegree ι R n).sub_mem hab hcb
      have hz : homogeneousComponent n (b.pbwEval (a - c)) = 0 := by
        rw [map_sub, map_sub, he, sub_self]
      rcases eq_zero_or_totalDegree_lt_of_homogeneousComponent_eq_zero
          ((mem_restrictTotalDegree _ _ _).mp hd) hz with hz' | hz'
      · have heq : a - c = 0 := b.pbwEval_bijective.injective (hz'.trans (map_zero _).symm)
        exact (sub_eq_zero.mp heq).symm ▸ hc
      · have hrest := ih _ hz' (a - c) (I.sub_mem ha (hJI hc))
          ((mem_restrictTotalDegree _ _ _).mpr le_rfl)
        simpa using J.add_mem hrest hc
  intro a ha
  exact step (b.pbwEval a).totalDegree a ha ((mem_restrictTotalDegree _ _ _).mpr le_rfl)

end Basis

/-- The universal enveloping algebra of a finite-dimensional Lie algebra
over a field is left Noetherian. -/
theorem isNoetherianRing_universalEnvelopingAlgebra
    {R L : Type*} [Field R] [LieRing L] [LieAlgebra R L] [FiniteDimensional R L] :
    IsNoetherianRing (UniversalEnvelopingAlgebra R L) := by
  classical
  let b := Module.finBasis R L
  have hs : StrictMono (leadingIdeal b) := by
    intro I J h
    exact lt_of_le_of_ne (leadingIdeal_mono b h.le) fun he ↦
      h.not_ge (le_of_leadingIdeal_le b h.le he.ge)
  let f (I : (Ideal (UniversalEnvelopingAlgebra R L))ᵒᵈ) :=
    OrderDual.toDual (leadingIdeal b (OrderDual.ofDual I))
  have hf : StrictMono f := fun _ _ h ↦ hs h
  let : IsNoetherianRing (MvPolynomial (Fin (Module.finrank R L)) R) := inferInstance
  exact isNoetherianRing_iff.mpr (isNoetherian_iff'.mpr hf.wellFoundedLT)

end Langlands.RealCoveringGroups
