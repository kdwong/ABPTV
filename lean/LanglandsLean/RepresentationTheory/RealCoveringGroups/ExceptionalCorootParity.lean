import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Parity quotients of the exceptional coroot lattices

These are calculations in the usual integer coordinates. The comparison
with the centers of the covering groups is a separate assertion.

The home node is `unitary_shimura.exceptional_coroot_parity_quotients`.
-/

namespace Langlands.RealCoveringGroups

open scoped BigOperators

private theorem cast_int_to_zmod_two_eq_zero_iff (a : ℤ) :
    (a : ZMod 2) = 0 ↔ Even a := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, even_iff_two_dvd]
  rfl

private theorem natCard_addQuotient_eq_two {A : Type*} [AddCommGroup A]
    (H : AddSubgroup A) (f : A →+ ZMod 2) (hker : f.ker = H)
    (x : A) (hx : f x = 1) :
    Nat.card (A ⧸ H) = 2 := by
  have hf : Function.Surjective f := by
    intro a
    fin_cases a
    · exact ⟨0, map_zero f⟩
    · exact ⟨x, hx⟩
  rw [← hker, Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hf).toEquiv,
    Nat.card_eq_fintype_card, ZMod.card]

private theorem dotProduct_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℤ) (i : ι) :
    (∑ j, x j * (Pi.single i 1 : ι → ℤ) j) = x i := by
  simp [Pi.single_apply, mul_ite]

/-- A vector pairs evenly with every even-sum integral tuple if and only
if its coordinates have a common parity.

Blueprint: unitary_shimura.exceptional_coroot_parity_quotients
-/
theorem forall_even_dotProduct_iff {ι : Type*} [Fintype ι]
    (i₀ : ι) (x : ι → ℤ) :
    (∀ y : ι → ℤ, Even (∑ i, y i) → Even (∑ i, x i * y i)) ↔
      ∀ i, (x i : ZMod 2) = (x i₀ : ZMod 2) := by
  classical
  constructor
  · intro h i
    rw [← sub_eq_zero, ← Int.cast_sub, cast_int_to_zmod_two_eq_zero_iff]
    let y : ι → ℤ := Pi.single i 1 - Pi.single i₀ 1
    have hy : Even (∑ j, y j) := by
      simp [y, Pi.sub_apply, Finset.sum_sub_distrib]
    simpa only [y, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, dotProduct_single]
      using h y hy
  · intro h y hy
    rw [← cast_int_to_zmod_two_eq_zero_iff] at hy ⊢
    push_cast at hy ⊢
    simp_rw [h]
    rw [← Finset.mul_sum, hy, mul_zero]

/-- In odd rank the radical of the type B coroot form consists of the
even-coordinate tuples, so the quotient by the short coroots has order one.

Blueprint: unitary_shimura.exceptional_coroot_parity_quotients
-/
theorem natCard_typeB_odd_parity_quotient {ι : Type*} [Fintype ι]
    (i₀ : ι) (hrank : Odd (Fintype.card ι))
    (L : AddSubgroup (ι → ℤ))
    (hL : ∀ x, x ∈ L ↔ Even (∑ i, x i) ∧
      ∀ y : ι → ℤ, Even (∑ i, y i) → Even (∑ i, x i * y i))
    (H : AddSubgroup L)
    (hH : ∀ x : L, x ∈ H ↔ ∀ i, Even (x.val i)) :
    Nat.card (L ⧸ H) = 1 := by
  have htop : H = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨hsum, hpair⟩ := (hL x.val).mp x.property
    have hparity := (forall_even_dotProduct_iff i₀ x.val).mp hpair
    have hsum₀ := (cast_int_to_zmod_two_eq_zero_iff _).mpr hsum
    push_cast at hsum₀
    have hx₀ : (x.val i₀ : ZMod 2) = 0 := by
      simpa only [hparity, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        hrank.natCast_zmod_two, one_mul] using hsum₀
    exact (hH x).mpr fun i ↦ (cast_int_to_zmod_two_eq_zero_iff _).mp
      ((hparity i).trans hx₀)
  rw [htop]
  exact AddSubgroup.index_top

/-- In type C the short coroots generate even-sum lattice, which has index two.

Blueprint: unitary_shimura.exceptional_coroot_parity_quotients
-/
theorem typeC_shortCoroot_closure_eq_evenSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ i₁ : ι) (hne : i₀ ≠ i₁) :
    let S : Set (ι → ℤ) :=
      {x | ∃ i j, i ≠ j ∧
        (x = Pi.single i 1 - Pi.single j 1 ∨ x = Pi.single i 1 + Pi.single j 1)}
    let H := AddSubgroup.closure S
    (∀ x, x ∈ H ↔ Even (∑ i, x i)) ∧
      Nat.card ((ι → ℤ) ⧸ H) = 2 := by
  classical
  dsimp only
  let S : Set (ι → ℤ) :=
    {x | ∃ i j, i ≠ j ∧
      (x = Pi.single i 1 - Pi.single j 1 ∨ x = Pi.single i 1 + Pi.single j 1)}
  let H := AddSubgroup.closure S
  let f : (ι → ℤ) →+ ZMod 2 := (Int.castAddHom (ZMod 2)).comp
    (∑ i : ι, Pi.evalAddMonoidHom (fun _ : ι ↦ ℤ) i)
  have hf (x : ι → ℤ) : f x = (↑(∑ i, x i) : ZMod 2) := by
    simp [f, AddMonoidHom.coe_finsetSum]
  have hdiff (i : ι) : Pi.single i 1 - Pi.single i₀ 1 ∈ H := by
    by_cases h : i = i₀
    · subst i
      simpa only [sub_self] using H.zero_mem
    · exact AddSubgroup.subset_closure ⟨i, i₀, h, Or.inl rfl⟩
  have htwo : (2 : ℤ) • Pi.single i₀ 1 ∈ H := by
    have hadd : Pi.single i₀ 1 + Pi.single i₁ 1 ∈ H :=
      AddSubgroup.subset_closure ⟨i₀, i₁, hne, Or.inr rfl⟩
    have hsub : Pi.single i₀ 1 - Pi.single i₁ 1 ∈ H :=
      AddSubgroup.subset_closure ⟨i₀, i₁, hne, Or.inl rfl⟩
    convert H.add_mem hadd hsub using 1
    rw [two_zsmul]
    abel
  have hker : f.ker = H := by
    apply le_antisymm
    · intro x hx
      rw [AddMonoidHom.mem_ker, hf, cast_int_to_zmod_two_eq_zero_iff] at hx
      obtain ⟨c, hc⟩ := hx
      have hsum : (∑ i, x i • (Pi.single i 1 - Pi.single i₀ 1)) ∈ H :=
        H.sum_mem fun i _ ↦ H.zsmul_mem (hdiff i) (x i)
      have hrest : c • ((2 : ℤ) • Pi.single i₀ 1) ∈ H := H.zsmul_mem htwo c
      have hdecomp : x = (∑ i, x i • (Pi.single i 1 - Pi.single i₀ 1)) +
          c • ((2 : ℤ) • Pi.single i₀ 1) := by
        ext j
        simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply]
        simp only [Int.zsmul_eq_mul, mul_sub]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
        have hsingle : (∑ i, x i * (Pi.single i 1 : ι → ℤ) j) = x j := by
          simp [Pi.single_apply, mul_ite]
        rw [hsingle, hc]
        ring
      rw [hdecomp]
      exact H.add_mem hsum hrest
    · refine (AddSubgroup.closure_le _).mpr ?_
      rintro x ⟨i, j, _, rfl | rfl⟩
      · change f (Pi.single i 1 - Pi.single j 1) = 0
        rw [hf, cast_int_to_zmod_two_eq_zero_iff]
        simp [Pi.sub_apply, Finset.sum_sub_distrib]
      · change f (Pi.single i 1 + Pi.single j 1) = 0
        rw [hf, cast_int_to_zmod_two_eq_zero_iff]
        simp [Pi.add_apply, Finset.sum_add_distrib]
  change (∀ x, x ∈ H ↔ Even (∑ i, x i)) ∧
    Nat.card ((ι → ℤ) ⧸ H) = 2
  have hmem (x : ι → ℤ) : x ∈ H ↔ Even (∑ i, x i) := by
    rw [← hker, AddMonoidHom.mem_ker, hf, cast_int_to_zmod_two_eq_zero_iff]
  exact ⟨hmem, natCard_addQuotient_eq_two H f hker (Pi.single i₀ 1) (by simp [hf])⟩

/-- In type C the short coroots generate the even-sum lattice. In even
rank the all-ones tuple lies in it, so adjoining that tuple leaves the
quotient of order two.

Blueprint: unitary_shimura.exceptional_coroot_parity_quotients
-/
theorem natCard_typeC_parity_quotient {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i₀ i₁ : ι) (hne : i₀ ≠ i₁) (hrank : Even (Fintype.card ι)) :
    let S : Set (ι → ℤ) :=
      {x | ∃ i j, i ≠ j ∧
        (x = Pi.single i 1 - Pi.single j 1 ∨ x = Pi.single i 1 + Pi.single j 1)}
    let H := AddSubgroup.closure S
    (∀ x, x ∈ H ↔ Even (∑ i, x i)) ∧
      (fun _ : ι ↦ (1 : ℤ)) ∈ H ∧ Nat.card ((ι → ℤ) ⧸ H) = 2 := by
  obtain ⟨hmem, hcard⟩ := typeC_shortCoroot_closure_eq_evenSum i₀ i₁ hne
  exact ⟨hmem, (hmem _).mpr (by
    simpa using (show Even (Fintype.card ι : ℤ) by exact_mod_cast hrank)), hcard⟩

/-- On the even-sum cocharacter lattice of type B, the half-sum character
pairs to one with every positive short-root coroot. Every integral-coordinate
character pairs evenly with the same coroot.

Blueprint: unitary_shimura.exceptional_coroot_parity_quotients
-/
theorem exists_typeB_character_odd_on_shortCoroots {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Y : AddSubgroup (ι → ℤ)) (hY : ∀ x, x ∈ Y ↔ Even (∑ i, x i)) :
    ∃ η : Y →+ ℤ, ∀ i, ∃ c : Y, (c : ι → ℤ) = Pi.single i 2 ∧ η c = 1 ∧
      ∀ v : ι → ℤ, Even (∑ j, v j * c.val j) := by
  let η : Y →+ ℤ := {
    toFun := fun x ↦ (∑ j, x.val j) / 2
    map_zero' := by simp
    map_add' := fun x y ↦ by
      change (∑ j, (x.val j + y.val j)) / 2 = (∑ j, x.val j) / 2 + (∑ j, y.val j) / 2
      rw [Finset.sum_add_distrib]
      obtain ⟨a, ha⟩ := (hY x.val).mp x.property
      obtain ⟨b, hb⟩ := (hY y.val).mp y.property
      omega }
  refine ⟨η, fun i ↦ ?_⟩
  have hc : (Pi.single i (2 : ℤ)) ∈ Y := (hY _).mpr (by simp)
  let c : Y := ⟨Pi.single i (2 : ℤ), hc⟩
  refine ⟨c, rfl, ?_, fun v ↦ ?_⟩
  · change (∑ j, (Pi.single i (2 : ℤ) : ι → ℤ) j) / 2 = 1
    simp
  · change Even (∑ j, v j * (Pi.single i (2 : ℤ) : ι → ℤ) j)
    have he : (∑ j, v j * (Pi.single i (2 : ℤ) : ι → ℤ) j) = v i * 2 := by
      simp [Pi.single_apply, mul_ite]
    rw [he]
    exact ⟨v i, by ring⟩

end Langlands.RealCoveringGroups
