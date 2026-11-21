import LanglandsLean.RepresentationTheory.RealCoveringGroups.SubsetPermutation
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Set.PowersetCard
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RepresentationTheory.Irreducible

/-!
# Signed permutations on subsets

Home node: `unitary_shimura.signed_subset_representations`.

For a finite set of coordinates, the signed permutation group is the semidirect
product of the diagonal signs by the permutations. On the coordinate vector
indexed by a subset, a diagonal sign acts by the product of its entries on
that subset. A permutation sends the vector to the one indexed by the image.
The even subgroup consists of elements with product of diagonal signs equal
to one.
-/

noncomputable section

open scoped BigOperators Classical

namespace Langlands.RealCoveringGroups

variable {ι : Type*}

/-- Permutations act on diagonal sign functions by inverse substitution. -/
def coordinateSignAction (ι : Type*) : Equiv.Perm ι →* MulAut (ι → ℤˣ) where
  toFun p :=
    { toFun := fun ε i ↦ ε (p.symm i)
      invFun := fun ε i ↦ ε (p i)
      left_inv := fun ε ↦ funext fun i ↦ by simp
      right_inv := fun ε ↦ funext fun i ↦ by simp
      map_mul' := fun _ _ ↦ rfl }
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

/-- The group of permutations with independent signs on the coordinates. -/
abbrev SignedPermutation (ι : Type*) :=
  (ι → ℤˣ) ⋊[coordinateSignAction ι] Equiv.Perm ι

private theorem subsetPermutation_mul (k : ℕ) (p q : Equiv.Perm ι) :
    subsetPermutation k (p * q) = subsetPermutation k p * subsetPermutation k q := by
  ext I : 1
  apply Subtype.ext
  exact (Finset.map_map q.toEmbedding p.toEmbedding I.1).symm

private theorem subsetPermutation_one (k : ℕ) :
    subsetPermutation k (1 : Equiv.Perm ι) = 1 := by
  ext I : 1
  apply Subtype.ext
  exact Finset.map_refl

private theorem subsetPermutation_transitive (k : ℕ)
    (I J : (Set.powersetCard ι k)) : ∃ p : Equiv.Perm ι, subsetPermutation k p I = J := by
  obtain ⟨p, hp⟩ := Equiv.Perm.exists_map_finset_eq I.1 J.1 (I.2.trans J.2.symm)
  exact ⟨p, Subtype.ext hp⟩

/-- The product of the signs on a specified subset, as a complex scalar. -/
def subsetSign (ε : ι → ℤˣ) (I : Finset ι) : ℂ :=
  ∏ i ∈ I, ((ε i : ℤ) : ℂ)

@[simp] theorem subsetSign_one (I : Finset ι) : subsetSign (1 : ι → ℤˣ) I = 1 := by
  simp [subsetSign]

@[simp] theorem subsetSign_mul (ε η : ι → ℤˣ) (I : Finset ι) :
    subsetSign (ε * η) I = subsetSign ε I * subsetSign η I := by
  simp [subsetSign, Pi.mul_apply, Finset.prod_mul_distrib]

theorem subsetSign_permute (p : Equiv.Perm ι) (ε : ι → ℤˣ) (I : Finset ι) :
    subsetSign (coordinateSignAction ι p ε) I =
      subsetSign ε (I.map p.symm.toEmbedding) := by
  simp [subsetSign, coordinateSignAction]

theorem subsetSign_ne_zero (ε : ι → ℤˣ) (I : Finset ι) : subsetSign ε I ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr (fun i _ ↦ Int.cast_ne_zero.mpr (Units.ne_zero (ε i)))

/-- The signed subset representation of the group of signed permutations.
Coefficients of subset vectors are written as functions on the subsets.

Blueprint: unitary_shimura.signed_subset_representations
-/
def signedSubsetRepresentation (k : ℕ) :
    Representation ℂ (SignedPermutation ι) ((Set.powersetCard ι k) → ℂ) where
  toFun g :=
    { toFun := fun v I ↦ subsetSign g.left I.1 * v ((subsetPermutation k g.right).symm I)
      map_add' := fun _ _ ↦ funext fun _ ↦ mul_add _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ by
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        ring }
  map_one' := by
    apply LinearMap.ext
    intro v
    funext I
    change subsetSign (1 : ι → ℤˣ) I.1 * v ((subsetPermutation k 1).symm I) = v I
    rw [subsetSign_one, one_mul, subsetPermutation_one]
    rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro v
    funext I
    change subsetSign (g.left * coordinateSignAction ι g.right h.left) I.1 *
        v ((subsetPermutation k (g.right * h.right)).symm I) =
      subsetSign g.left I.1 *
        (subsetSign h.left ((subsetPermutation k g.right).symm I).1 *
          v ((subsetPermutation k h.right).symm ((subsetPermutation k g.right).symm I)))
    rw [subsetSign_mul, subsetSign_permute, subsetPermutation_mul]
    change (_ * subsetSign h.left ((subsetPermutation k g.right).symm I).1) * _ = _
    rw [mul_assoc]
    rfl

@[simp] theorem signedSubsetRepresentation_apply (k : ℕ) (g : SignedPermutation ι)
    (v : (Set.powersetCard ι k) → ℂ) (I : (Set.powersetCard ι k)) :
    signedSubsetRepresentation k g v I =
      subsetSign g.left I.1 * v ((subsetPermutation k g.right).symm I) := rfl

private theorem subsetSign_single (i : ι) (I : Finset ι) :
    subsetSign (Pi.mulSingle i (-1 : ℤˣ)) I = if i ∈ I then -1 else 1 := by
  classical
  unfold subsetSign
  by_cases hi : i ∈ I
  · rw [if_pos hi, Finset.prod_eq_single_of_mem i hi]
    · simp
    · intro j _ hji
      simp [Pi.mulSingle_eq_of_ne hji]
  · rw [if_neg hi]
    apply Finset.prod_eq_one
    intro j hj
    have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
    simp [Pi.mulSingle_eq_of_ne hji]

private theorem subsetSign_separates (I J : Finset ι) (h : I ≠ J) :
    ∃ ε : ι → ℤˣ, subsetSign ε I ≠ subsetSign ε J := by
  classical
  have hex : ∃ i, ¬ (i ∈ I ↔ i ∈ J) := by
    by_contra! h'
    exact h (Finset.ext h')
  obtain ⟨i, hi⟩ := hex
  refine ⟨Pi.mulSingle i (-1), ?_⟩
  rw [subsetSign_single, subsetSign_single]
  by_cases hI : i ∈ I <;> by_cases hJ : i ∈ J <;> simp_all <;> norm_num

section EvenSigns

variable [Fintype ι]

/-- The total product of the diagonal signs is a character of the signed
permutation group. -/
def totalCoordinateSign : SignedPermutation ι →* ℂ where
  toFun g := subsetSign g.left Finset.univ
  map_one' := subsetSign_one _
  map_mul' g h := by
    change subsetSign (g.left * coordinateSignAction ι g.right h.left) _ = _
    rw [subsetSign_mul, subsetSign_permute, Finset.map_univ_equiv]

/-- The even signed permutation group, the kernel of the total sign.

Blueprint: unitary_shimura.signed_subset_representations
-/
def evenSignedPermutation : Subgroup (SignedPermutation ι) :=
  (totalCoordinateSign (ι := ι)).ker

omit [Fintype ι] in
private theorem subsetSign_sq (ε : ι → ℤˣ) (I : Finset ι) : subsetSign ε I ^ 2 = 1 := by
  rw [pow_two, ← subsetSign_mul]
  have he : ε * ε = 1 := by
    funext i
    change ε i * ε i = 1
    rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
  rw [he, subsetSign_one]

/-- Complementation multiplies a subset character by the total sign.

Blueprint: unitary_shimura.signed_subset_representations
-/
theorem subsetSign_compl_eq_total_mul (ε : ι → ℤˣ) (I : Finset ι) :
    subsetSign ε Iᶜ = subsetSign ε Finset.univ * subsetSign ε I := by
  have h : subsetSign ε I * subsetSign ε Iᶜ = subsetSign ε Finset.univ := by
    unfold subsetSign
    have hd : Disjoint I Iᶜ := by simp [Finset.disjoint_left]
    rw [← Finset.prod_union hd, Finset.union_compl]
  have hs := subsetSign_sq ε I
  rw [pow_two] at hs
  apply mul_left_cancel₀ (subsetSign_ne_zero ε I)
  rw [h, mul_left_comm, hs, mul_one]

/-- The total coordinate sign takes values one and minus one. -/
theorem totalCoordinateSign_one_or_neg (g : SignedPermutation ι) :
    totalCoordinateSign g = 1 ∨ totalCoordinateSign g = -1 := by
  have hs : (totalCoordinateSign g) ^ 2 = 1 := subsetSign_sq g.left _
  have h : (totalCoordinateSign g - 1) * (totalCoordinateSign g + 1) = 0 := by
    linear_combination hs
  exact (mul_eq_zero.mp h).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left

private theorem subsetSign_even_separates (I J : Finset ι) (h : I ≠ J) (hc : Iᶜ ≠ J) :
    ∃ ε : ι → ℤˣ, subsetSign ε Finset.univ = 1 ∧ subsetSign ε I ≠ subsetSign ε J := by
  classical
  have hd : ∃ i, ¬ (i ∈ I ↔ i ∈ J) := by
    by_contra! h'
    exact h (Finset.ext h')
  have hs : ∃ j, (j ∈ I ↔ j ∈ J) := by
    by_contra! h'
    apply hc
    ext j
    simp only [Finset.mem_compl]
    specialize h' j
    tauto
  obtain ⟨i, hi⟩ := hd
  obtain ⟨j, hj⟩ := hs
  refine ⟨Pi.mulSingle i (-1) * Pi.mulSingle j (-1), ?_, ?_⟩
  · rw [subsetSign_mul, subsetSign_single, subsetSign_single]
    simp
  · rw [subsetSign_mul, subsetSign_mul]
    have hneq : subsetSign (Pi.mulSingle i (-1)) I ≠ subsetSign (Pi.mulSingle i (-1)) J := by
      rw [subsetSign_single, subsetSign_single]
      by_cases hI : i ∈ I <;> by_cases hJ : i ∈ J <;> simp_all <;> norm_num
    have heq : subsetSign (Pi.mulSingle j (-1)) I = subsetSign (Pi.mulSingle j (-1)) J := by
      rw [subsetSign_single, subsetSign_single]
      simp only [hj]
    rw [← heq]
    exact fun h' ↦ hneq (mul_right_cancel₀ (subsetSign_ne_zero _ _) h')

/-- Two subset characters agree on all even sign changes precisely when the
subsets are equal or complementary.

Blueprint: unitary_shimura.signed_subset_representations
-/
theorem forall_even_subsetSign_eq_iff (I J : Finset ι) :
    (∀ ε : ι → ℤˣ, subsetSign ε Finset.univ = 1 → subsetSign ε I = subsetSign ε J) ↔
      I = J ∨ Iᶜ = J := by
  constructor
  · intro h
    by_contra! h'
    obtain ⟨ε, he, hne⟩ := subsetSign_even_separates I J h'.1 h'.2
    exact hne (h ε he)
  · rintro (rfl | rfl) ε he
    · rfl
    · rw [subsetSign_compl_eq_total_mul, he, one_mul]

omit [Fintype ι] in
private theorem subsetSign_product_eq_one_iff (ε : ι → ℤˣ) (I J : Finset ι) :
    subsetSign ε I * subsetSign ε J = 1 ↔ subsetSign ε I = subsetSign ε J := by
  have h := subsetSign_sq ε J
  rw [pow_two] at h
  constructor
  · intro h'
    exact mul_right_cancel₀ (subsetSign_ne_zero ε J) (h'.trans h.symm)
  · intro h'
    rw [h', h]

/-- In a tensor of coordinate wedge bases, the simultaneous even diagonal
signs fix exactly the coefficients on equal or complementary subsets.

Blueprint: unitary_shimura.signed_subset_representations
-/
theorem evenDiagonalSign_fixed_iff {X : Type*} (I J : X → Finset ι) (v : X → ℂ) :
    (∀ ε : ι → ℤˣ, subsetSign ε Finset.univ = 1 → ∀ x,
      subsetSign ε (I x) * subsetSign ε (J x) * v x = v x) ↔
      ∀ x, v x ≠ 0 → I x = J x ∨ (I x)ᶜ = J x := by
  constructor
  · intro h x hx
    apply (forall_even_subsetSign_eq_iff (I x) (J x)).mp
    intro ε hε
    apply (subsetSign_product_eq_one_iff ε (I x) (J x)).mp
    apply mul_right_cancel₀ hx
    simpa using h ε hε x
  · intro h ε hε x
    by_cases hx : v x = 0
    · simp [hx]
    have he := (forall_even_subsetSign_eq_iff (I x) (J x)).mpr (h x hx) ε hε
    rw [(subsetSign_product_eq_one_iff ε (I x) (J x)).mpr he, one_mul]

omit [Fintype ι] in
/-- With independent diagonal signs, fixed coefficients in a tensor of
coordinate wedge bases are supported on the pairs of equal subsets.

Blueprint: unitary_shimura.signed_subset_representations
-/
theorem diagonalSign_fixed_iff {X : Type*} (I J : X → Finset ι) (v : X → ℂ) :
    (∀ ε : ι → ℤˣ, ∀ x, subsetSign ε (I x) * subsetSign ε (J x) * v x = v x) ↔
      ∀ x, v x ≠ 0 → I x = J x := by
  constructor
  · intro h x hx
    by_contra hne
    obtain ⟨ε, hε⟩ := subsetSign_separates (I x) (J x) hne
    apply hε
    apply (subsetSign_product_eq_one_iff ε (I x) (J x)).mp
    apply mul_right_cancel₀ hx
    simpa using h ε x
  · intro h ε x
    by_cases hx : v x = 0
    · simp [hx]
    rw [h x hx, ← pow_two, subsetSign_sq, one_mul]

end EvenSigns

section InvariantSubspaces

variable {X : Type*}

private theorem isolate_subset_coordinates (L : Submodule ℂ (X → ℂ)) (x : X)
    (v : X → ℂ) (hv : v ∈ L) (s : Finset X)
    (hsep : ∀ y ∈ s, ∃ d : X → ℂ, d x ≠ d y ∧
      ∀ w ∈ L, (fun i ↦ d i * w i) ∈ L) :
    ∃ w ∈ L, w x = v x ∧ ∀ y ∈ s, w y = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨v, hv, rfl, by simp⟩
  | insert y s _ ih =>
    obtain ⟨w, hw, hwx, hws⟩ := ih (fun j hj ↦ hsep j (Finset.mem_insert_of_mem hj))
    obtain ⟨d, hd, hL⟩ := hsep y (Finset.mem_insert_self _ _)
    let u : X → ℂ := (d x - d y)⁻¹ • ((fun i ↦ d i * w i) - d y • w)
    have hu (i : X) : u i = (d x - d y)⁻¹ * ((d i - d y) * w i) := by
      change (d x - d y)⁻¹ * (d i * w i - d y * w i) = _
      rw [sub_mul]
    refine ⟨u, L.smul_mem _ (L.sub_mem (hL _ hw) (L.smul_mem _ hw)), ?_, ?_⟩
    · rw [hu, ← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hd), one_mul, hwx]
    · intro j hj
      rw [hu]
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simp
      · simp [hws j hj]

end InvariantSubspaces

section Irreducibility

variable [Fintype ι]

private theorem signedSubsetRepresentation_isIrreducible_of_separation {G : Type*} [Group G]
    (f : G →* SignedPermutation ι) (k : ℕ) (hk : k ≤ Fintype.card ι)
    (hperm : ∀ p : Equiv.Perm ι, ∃ g : G, f g = SemidirectProduct.inr p)
    (hsep : ∀ I J : (Set.powersetCard ι k), I ≠ J →
      ∃ g : G, (f g).right = 1 ∧ subsetSign (f g).left I.1 ≠ subsetSign (f g).left J.1) :
    Representation.IsIrreducible ((signedSubsetRepresentation k).comp f) := by
  classical
  let X := (Set.powersetCard ι k)
  let ρ : Representation ℂ G (X → ℂ) := (signedSubsetRepresentation k).comp f
  change IsSimpleOrder (Subrepresentation ρ)
  obtain ⟨I, hI⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι)) (by simpa using hk)
  have : Nonempty X := ⟨⟨I, hI.2⟩⟩
  have : Nontrivial (Subrepresentation ρ) :=
    ⟨⊥, ⊤, fun h ↦ bot_ne_top (congrArg Subrepresentation.toSubmodule h)⟩
  refine ⟨?_⟩
  · intro L
    by_cases hL : L = ⊥
    · exact Or.inl hL
    right
    have hsub : L.toSubmodule ≠ ⊥ :=
      fun h ↦ hL (Subrepresentation.toSubmodule_injective h)
    obtain ⟨v, hv, hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hsub
    have hcoord : ∃ I : X, v I ≠ 0 := by
      by_contra! h
      exact hv₀ (funext h)
    obtain ⟨I, hI⟩ := hcoord
    obtain ⟨w, hw, hwI, hw₀⟩ := isolate_subset_coordinates L.toSubmodule I v hv
      (Finset.univ.erase I) (fun J hJ ↦ by
        have hIJ : I ≠ J := (Finset.ne_of_mem_erase hJ).symm
        obtain ⟨g, hg, hIJ'⟩ := hsep I J hIJ
        refine ⟨fun J ↦ subsetSign (f g).left J.1, hIJ', fun u hu ↦ ?_⟩
        have hr := L.apply_mem_toSubmodule g hu
        have hval : ρ g u = fun J ↦ subsetSign (f g).left J.1 * u J := by
          funext J
          change subsetSign (f g).left J.1 * u ((subsetPermutation k (f g).right).symm J) = _
          rw [hg, subsetPermutation_one]
          rfl
        rwa [hval] at hr)
    have hsingle : Pi.single I (1 : ℂ) ∈ L.toSubmodule := by
      have hmem := L.toSubmodule.smul_mem (v I)⁻¹ hw
      convert hmem using 1
      funext J
      by_cases h : J = I
      · subst J
        simp [hwI, hI]
      · simp [Pi.single_eq_of_ne h, hw₀ J (by simp [h])]
    have hall (J : X) : Pi.single J (1 : ℂ) ∈ L.toSubmodule := by
      obtain ⟨p, hp⟩ := subsetPermutation_transitive k I J
      obtain ⟨g, hg⟩ := hperm p
      have hmem := L.apply_mem_toSubmodule g hsingle
      convert hmem using 1
      funext T
      change _ = subsetSign (f g).left T.1 * (Pi.single I (1 : ℂ) : X → ℂ)
        ((subsetPermutation k (f g).right).symm T)
      rw [hg]
      simp only [SemidirectProduct.left_inr, SemidirectProduct.right_inr, subsetSign_one, one_mul]
      have h : (subsetPermutation k p).symm T = I ↔ T = J := by
        rw [Equiv.symm_apply_eq, hp]
      by_cases hT : T = J
      · rw [h.mpr hT]
        simp [hT]
      · simp [Pi.single_eq_of_ne hT, Pi.single_eq_of_ne (h.not.mpr hT)]
    apply Subrepresentation.toSubmodule_injective
    change L.toSubmodule = ⊤
    apply top_unique
    intro u _
    rw [← Finset.univ_sum_single u]
    apply Submodule.sum_mem
    intro J _
    convert L.toSubmodule.smul_mem (u J) (hall J) using 1
    funext T
    by_cases h : T = J <;> simp [h, Pi.single_eq_of_ne]

/-- The signed subset representation of the full signed permutation group
is irreducible for every subset size between zero and the number of
coordinates.

Blueprint: unitary_shimura.signed_subset_representations
-/
theorem signedSubsetRepresentation_irreducible (k : ℕ) (hk : k ≤ Fintype.card ι) :
    Representation.IsIrreducible (signedSubsetRepresentation (ι := ι) k) := by
  change Representation.IsIrreducible
    ((signedSubsetRepresentation (ι := ι) k).comp (MonoidHom.id _))
  refine signedSubsetRepresentation_isIrreducible_of_separation _ k hk
    (fun p ↦ ⟨SemidirectProduct.inr p, rfl⟩) ?_
  intro I J hIJ
  obtain ⟨ε, hε⟩ := subsetSign_separates I.1 J.1 (fun h ↦ hIJ (Subtype.ext h))
  exact ⟨SemidirectProduct.inl ε, rfl, hε⟩

/-- Away from the middle subset size, restriction to the even signed
permutation group is irreducible.

Blueprint: unitary_shimura.signed_subset_representations
-/
theorem signedSubsetRepresentation_even_irreducible (k : ℕ) (hk : k ≤ Fintype.card ι)
    (hm : 2 * k ≠ Fintype.card ι) :
    Representation.IsIrreducible
      ((signedSubsetRepresentation k).comp (evenSignedPermutation (ι := ι)).subtype) := by
  refine signedSubsetRepresentation_isIrreducible_of_separation _ k hk ?_ ?_
  · intro p
    refine ⟨⟨SemidirectProduct.inr p, ?_⟩, rfl⟩
    exact subsetSign_one _
  · intro I J hIJ
    have hne : I.1 ≠ J.1 := fun h ↦ hIJ (Subtype.ext h)
    have hnc : I.1ᶜ ≠ J.1 := by
      intro h
      have hh := congrArg Finset.card h
      rw [Finset.card_compl, I.2, J.2] at hh
      omega
    obtain ⟨ε, he, hε⟩ := subsetSign_even_separates I.1 J.1 hne hnc
    exact ⟨⟨SemidirectProduct.inl ε, he⟩, rfl, hε⟩

end Irreducibility

section ReflectionPairs

private theorem subsetPermutation_swap_fixed (k : ℕ) (a b : ι)
    (I : (Set.powersetCard ι k)) (h : a ∈ I.1 ↔ b ∈ I.1) :
    (subsetPermutation k (Equiv.swap a b)).symm I = I := by
  apply Subtype.ext
  ext i
  change i ∈ I.1.map (Equiv.swap a b).symm.toEmbedding ↔ i ∈ I.1
  rw [Finset.mem_map_equiv, Equiv.symm_symm]
  by_cases ha : i = a
  · subst i
    simpa using h.symm
  by_cases hb : i = b
  · subst i
    simpa using h
  rw [Equiv.swap_apply_of_ne_of_ne ha hb]

private theorem zero_of_signedSubset_swap_fixed (k : ℕ) (a b : ι)
    (v : (Set.powersetCard ι k) → ℂ)
    (hv : signedSubsetRepresentation k (SemidirectProduct.inr (Equiv.swap a b)) v = -v)
    (I : (Set.powersetCard ι k)) (h : a ∈ I.1 ↔ b ∈ I.1) : v I = 0 := by
  have he := congrFun hv I
  simp only [signedSubsetRepresentation_apply, SemidirectProduct.left_inr,
    SemidirectProduct.right_inr, subsetSign_one, one_mul, Pi.neg_apply,
    subsetPermutation_swap_fixed k a b I h] at he
  linear_combination (1 / 2 : ℂ) * he

/-- The two transpositions on three successive coordinates have no common
negative eigenvector in the signed subset representation.

Blueprint: unitary_shimura.signed_subset_representations
-/
theorem signedSubsetRepresentation_eq_zero_of_adjacent_swaps (k : ℕ) (a b c : ι)
    (hbc : b ≠ c) (hac : a ≠ c)
    (v : (Set.powersetCard ι k) → ℂ)
    (h₁ : signedSubsetRepresentation k (SemidirectProduct.inr (Equiv.swap a b)) v = -v)
    (h₂ : signedSubsetRepresentation k (SemidirectProduct.inr (Equiv.swap b c)) v = -v) :
    v = 0 := by
  let s : SignedPermutation ι := SemidirectProduct.inr (Equiv.swap a b)
  let t : SignedPermutation ι := SemidirectProduct.inr (Equiv.swap b c)
  let ρ := signedSubsetRepresentation (ι := ι) k
  have hperm : Equiv.swap a b * Equiv.swap b c * Equiv.swap a b = Equiv.swap a c := by
    rw [Equiv.mul_swap_eq_swap_mul (Equiv.swap a b) b c, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm, mul_assoc, Equiv.swap_mul_self, mul_one]
  have hst : s * t * s = SemidirectProduct.inr (Equiv.swap a c) := by
    dsimp [s, t]
    rw [← map_mul, ← map_mul, hperm]
  have h₃ : ρ (SemidirectProduct.inr (Equiv.swap a c)) v = -v := by
    rw [← hst, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
    change ρ s (ρ t (ρ s v)) = -v
    rw [h₁, map_neg, h₂, neg_neg, h₁]
  funext I
  change v I = 0
  by_cases hI : a ∈ I.1 ↔ b ∈ I.1
  · exact zero_of_signedSubset_swap_fixed k a b v h₁ I hI
  by_cases hJ : b ∈ I.1 ↔ c ∈ I.1
  · exact zero_of_signedSubset_swap_fixed k b c v h₂ I hJ
  exact zero_of_signedSubset_swap_fixed k a c v h₃ I (by tauto)

/-- A transposition and a sign change on one of its two coordinates have
no common negative eigenvector in the signed subset representation.

Blueprint: unitary_shimura.signed_subset_representations
-/
theorem signedSubsetRepresentation_eq_zero_of_swap_flip (k : ℕ) (a b : ι)
    (v : (Set.powersetCard ι k) → ℂ)
    (hs : signedSubsetRepresentation k (SemidirectProduct.inr (Equiv.swap a b)) v = -v)
    (ht : signedSubsetRepresentation k (SemidirectProduct.inl (Pi.mulSingle b (-1))) v = -v) :
    v = 0 := by
  have hb (I : (Set.powersetCard ι k)) (h : b ∉ I.1) : v I = 0 := by
    have he := congrFun ht I
    simp only [signedSubsetRepresentation_apply, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, subsetSign_single, if_neg h, one_mul, Pi.neg_apply,
      subsetPermutation_one] at he
    change v I = -v I at he
    linear_combination (1 / 2 : ℂ) * he
  funext I
  change v I = 0
  by_cases hbI : b ∈ I.1
  · by_cases haI : a ∈ I.1
    · exact zero_of_signedSubset_swap_fixed k a b v hs I (iff_of_true haI hbI)
    let J := (subsetPermutation k (Equiv.swap a b)).symm I
    have hbJ : b ∉ J.1 := by
      change b ∉ I.1.map (Equiv.swap a b).symm.toEmbedding
      rwa [Finset.mem_map_equiv, Equiv.symm_symm, Equiv.swap_apply_right]
    have he := congrFun hs I
    simp only [signedSubsetRepresentation_apply, SemidirectProduct.left_inr,
      SemidirectProduct.right_inr, subsetSign_one, one_mul, Pi.neg_apply] at he
    change v J = -v I at he
    rw [hb J hbJ, eq_comm, neg_eq_zero] at he
    exact he
  · exact hb I hbI

end ReflectionPairs

end Langlands.RealCoveringGroups
