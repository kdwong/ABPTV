import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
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

/-- In even rank, the radical of the type B coroot form modulo the
even-coordinate tuples has order two.

Blueprint: unitary_shimura.exceptional_coroot_parity_quotients
-/
theorem natCard_typeB_parity_quotient {ι : Type*} [Fintype ι]
    (i₀ : ι) (hrank : Even (Fintype.card ι))
    (L : AddSubgroup (ι → ℤ))
    (hL : ∀ x, x ∈ L ↔ Even (∑ i, x i) ∧
      ∀ y : ι → ℤ, Even (∑ i, y i) → Even (∑ i, x i * y i))
    (H : AddSubgroup L)
    (hH : ∀ x : L, x ∈ H ↔ ∀ i, Even (x.val i)) :
    Nat.card (L ⧸ H) = 2 := by
  let f : L →+ ZMod 2 :=
    (Int.castAddHom (ZMod 2)).comp ((Pi.evalAddMonoidHom (fun _ : ι ↦ ℤ) i₀).comp L.subtype)
  have hker : f.ker = H := by
    ext x
    have hx := (forall_even_dotProduct_iff i₀ x.val).mp ((hL x.val).mp x.property).2
    rw [AddMonoidHom.mem_ker, hH]
    change ((x.val i₀ : ℤ) : ZMod 2) = 0 ↔ _
    simp only [← cast_int_to_zmod_two_eq_zero_iff, hx]
    exact ⟨fun h _ ↦ h, fun h ↦ h i₀⟩
  have hone : (fun _ : ι ↦ (1 : ℤ)) ∈ L := by
    refine (hL _).mpr ⟨?_, ?_⟩
    · simpa using (show Even (Fintype.card ι : ℤ) by exact_mod_cast hrank)
    · exact (forall_even_dotProduct_iff i₀ _).mpr (fun _ ↦ rfl)
  apply natCard_addQuotient_eq_two H f hker ⟨fun _ ↦ 1, hone⟩
  exact Int.cast_one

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

/-- The short type B coroots generate the subgroup of the radical
consisting of tuples with even coordinates.

Blueprint: unitary_shimura.exceptional_coroot_parity_quotients
-/
theorem mem_typeB_shortCoroot_closure_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : AddSubgroup (ι → ℤ)) (hL : ∀ i, Pi.single i (2 : ℤ) ∈ L)
    (x : L) :
    x ∈ AddSubgroup.closure {y : L | ∃ i, (y : ι → ℤ) = Pi.single i 2} ↔
      ∀ i, Even (x.val i) := by
  classical
  let S : Set L := {y | ∃ i, (y : ι → ℤ) = Pi.single i 2}
  let H := AddSubgroup.closure S
  constructor
  · intro hx
    induction hx using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨i, hi⟩ := hy
      intro j
      by_cases h : j = i <;> simp [hi, h]
    | zero => intro i; exact ⟨0, rfl⟩
    | add y z hy hz hye hze => intro i; exact (hye i).add (hze i)
    | neg y hy hye => intro i; exact (hye i).neg
  · intro hx
    choose c hc using hx
    let v (i : ι) : L := ⟨Pi.single i 2, hL i⟩
    have hv (i : ι) : v i ∈ H := AddSubgroup.subset_closure ⟨i, rfl⟩
    have hsum : (∑ i, c i • v i) ∈ H := H.sum_mem fun i _ ↦ H.zsmul_mem (hv i) (c i)
    have he : (∑ i, c i • v i) = x := by
      apply Subtype.ext
      ext j
      change L.subtype (∑ i, c i • v i) j = x.val j
      rw [map_sum, show (∑ i, L.subtype (c i • v i)) = ∑ i, c i • L.subtype (v i) by
        simp only [map_zsmul]]
      simp only [v, Finset.sum_apply, Pi.smul_apply, Int.zsmul_eq_mul]
      rw [Finset.sum_eq_single j]
      · change c j * (Pi.single j 2 : ι → ℤ) j = x.val j
        rw [Pi.single_eq_same, hc j, mul_two]
      · intro i _ hi
        change c i * (Pi.single i 2 : ι → ℤ) j = 0
        rw [Pi.single_eq_of_ne hi.symm, mul_zero]
      · intro hj
        exact (hj (Finset.mem_univ j)).elim
    exact he ▸ hsum

/-- A surjective homomorphism with kernel contained in the subgroup generated
by the prescribed coroots preserves the order of the quotient by that subgroup.

Blueprint: unitary_shimura.exceptional_coroot_parity_quotients
-/
theorem natCard_quotient_projected_coroots {L Z : Type*} [AddCommGroup L] [CommGroup Z]
    (S : Set L) (q : Multiplicative L →* Z) (hq : Function.Surjective q)
    (hk : q.ker ≤ (AddSubgroup.closure S).toSubgroup) :
    Nat.card (Z ⧸ Subgroup.closure (q '' (Multiplicative.toAdd ⁻¹' S))) =
      Nat.card (L ⧸ AddSubgroup.closure S) := by
  rw [← MonoidHom.map_closure, ← AddSubgroup.toSubgroup_closure]
  change ((AddSubgroup.closure S).toSubgroup.map q).index = (AddSubgroup.closure S).index
  rw [Subgroup.index_map_eq _ hq hk, AddSubgroup.index_toSubgroup]

/-- The type B quotient by the images of the short coroots has order two
whenever the radical is evaluated surjectively with even-coordinate kernel.

Blueprint: unitary_shimura.exceptional_coroot_parity_quotients
-/
theorem natCard_typeB_projected_shortCoroot_quotient
    {ι Z I : Type*} [Fintype ι] [DecidableEq ι] [CommGroup Z]
    (i₀ : ι) (hrank : Even (Fintype.card ι))
    (L : AddSubgroup (ι → ℤ))
    (hL : ∀ x, x ∈ L ↔ Even (∑ i, x i) ∧
      ∀ y : ι → ℤ, Even (∑ i, y i) → Even (∑ i, x i * y i))
    (q : Multiplicative L →* Z) (hq : Function.Surjective q)
    (hk : ∀ x : L, q (Multiplicative.ofAdd x) = 1 → ∀ i, Even (x.val i))
    (m : I → Z)
    (hm : Set.range m = q '' {x : Multiplicative L |
      ∃ i, (x.toAdd : ι → ℤ) = Pi.single i 2}) :
    Nat.card (Z ⧸ Subgroup.closure (Set.range m)) = 2 := by
  let S : Set L := {x | ∃ i, (x : ι → ℤ) = Pi.single i 2}
  have hv (i : ι) : (Pi.single i (2 : ℤ)) ∈ L := by
    refine (hL _).mpr ⟨by simp, (forall_even_dotProduct_iff i₀ _).mpr ?_⟩
    have hz (j : ι) : ((Pi.single i 2 : ι → ℤ) j : ZMod 2) = 0 := by
      apply (cast_int_to_zmod_two_eq_zero_iff _).mpr
      by_cases h : i = j <;> simp [h]
    intro j
    rw [hz j, hz i₀]
  have hH (x : L) : x ∈ AddSubgroup.closure S ↔ ∀ i, Even (x.val i) :=
    mem_typeB_shortCoroot_closure_iff L hv x
  have hk' : q.ker ≤ (AddSubgroup.closure S).toSubgroup :=
    fun x hx ↦ (hH x.toAdd).mpr (hk x.toAdd hx)
  rw [hm]
  exact (natCard_quotient_projected_coroots S q hq hk').trans
    (natCard_typeB_parity_quotient i₀ hrank L hL _ hH)

/-- In type C the projected short coroots generate an index-two subgroup.
It contains the image of the all-ones tuple in even rank.

Blueprint: unitary_shimura.exceptional_coroot_parity_quotients
-/
theorem typeC_projected_shortCoroot_quotient
    {ι Z I : Type*} [Fintype ι] [DecidableEq ι] [CommGroup Z]
    (i₀ i₁ : ι) (hne : i₀ ≠ i₁) (hrank : Even (Fintype.card ι))
    (q : Multiplicative (ι → ℤ) →* Z) (hq : Function.Surjective q)
    (hk : ∀ x : ι → ℤ, q (Multiplicative.ofAdd x) = 1 → Even (∑ i, x i))
    (m : I → Z)
    (hm : Set.range m = q '' {x : Multiplicative (ι → ℤ) | ∃ i j, i ≠ j ∧
      (x.toAdd = Pi.single i 1 - Pi.single j 1 ∨ x.toAdd = Pi.single i 1 + Pi.single j 1)}) :
    q (Multiplicative.ofAdd (fun _ ↦ (1 : ℤ))) ∈ Subgroup.closure (Set.range m) ∧
      Nat.card (Z ⧸ Subgroup.closure (Set.range m)) = 2 := by
  let S : Set (ι → ℤ) := {x | ∃ i j, i ≠ j ∧
    (x = Pi.single i 1 - Pi.single j 1 ∨ x = Pi.single i 1 + Pi.single j 1)}
  obtain ⟨hH, hOne, hCard⟩ := natCard_typeC_parity_quotient i₀ i₁ hne hrank
  have hk' : q.ker ≤ (AddSubgroup.closure S).toSubgroup :=
    fun x hx ↦ (hH x.toAdd).mpr (hk x.toAdd hx)
  rw [hm]
  constructor
  · have hmem : q (Multiplicative.ofAdd (fun _ ↦ (1 : ℤ))) ∈
        ((AddSubgroup.closure S).toSubgroup).map q :=
      ⟨Multiplicative.ofAdd (fun _ ↦ 1), hOne, rfl⟩
    rwa [AddSubgroup.toSubgroup_closure, MonoidHom.map_closure] at hmem
  · exact (natCard_quotient_projected_coroots S q hq hk').trans hCard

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

/-- In the standard coordinates of type F₄, the parity radical of the
even-sum coroot lattice is generated by the short coroots (2e_i) and
(e_1+e_2+e_3+e_4).

Blueprint: unitary_shimura.exceptional_coroot_parity_quotients
-/
theorem typeF4_radical_generated_by_shortCoroots
    (L : AddSubgroup (Fin 4 → ℤ))
    (hL : ∀ x, x ∈ L ↔ Even (∑ i, x i) ∧
      ∀ y : Fin 4 → ℤ, Even (∑ i, y i) → Even (∑ i, x i * y i)) :
    AddSubgroup.closure {x : L | (∃ i, x.val = Pi.single i 2) ∨
      x.val = fun _ ↦ 1} = ⊤ := by
  let S : Set L := {x : L | ∃ i, x.val = Pi.single i 2}
  let H : AddSubgroup L := AddSubgroup.closure
    {x : L | (∃ i, x.val = Pi.single i 2) ∨ x.val = fun _ ↦ 1}
  have htwo (i : Fin 4) : (Pi.single i (2 : ℤ)) ∈ L := by
    refine (hL _).mpr ⟨by simp, (forall_even_dotProduct_iff 0 _).mpr ?_⟩
    have hz (j : Fin 4) : ((Pi.single i 2 : Fin 4 → ℤ) j : ZMod 2) = 0 := by
      apply (cast_int_to_zmod_two_eq_zero_iff _).mpr
      by_cases h : i = j <;> simp [h]
    intro j
    rw [hz j, hz 0]
  let one : L := ⟨fun _ ↦ 1, (hL _).mpr ⟨by decide,
    (forall_even_dotProduct_iff 0 _).mpr (fun _ ↦ rfl)⟩⟩
  have hone : one ∈ H := AddSubgroup.subset_closure (Or.inr rfl)
  have hSH : AddSubgroup.closure S ≤ H :=
    (AddSubgroup.closure_le _).mpr fun _ hx ↦ AddSubgroup.subset_closure (Or.inl hx)
  apply top_unique
  intro x _
  have hpar := (forall_even_dotProduct_iff 0 x.val).mp ((hL _).mp x.property).2
  have heven (y : L) (hy : ∀ i, (y.val i : ZMod 2) = 0) : y ∈ H :=
    hSH ((mem_typeB_shortCoroot_closure_iff L htwo y).mpr
      fun i ↦ (cast_int_to_zmod_two_eq_zero_iff _).mp (hy i))
  rcases (show (x.val 0 : ZMod 2) = 0 ∨ (x.val 0 : ZMod 2) = 1 by
    generalize (x.val 0 : ZMod 2) = b
    fin_cases b
    · exact Or.inl rfl
    · exact Or.inr rfl) with hzero | hone'
  · exact heven x fun i ↦ (hpar i).trans hzero
  · have hsub : x - one ∈ H := heven (x - one) fun i ↦ by
      change ((x.val i - 1 : ℤ) : ZMod 2) = 0
      rw [Int.cast_sub, Int.cast_one, hpar i, hone', sub_self]
    simpa only [sub_add_cancel] using H.add_mem hsub hone



end Langlands.RealCoveringGroups
