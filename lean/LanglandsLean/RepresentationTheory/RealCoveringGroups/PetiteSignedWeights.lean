import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteSymmetric
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SignedSubsetRepresentations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.QuotientRepresentationIrreducibility
import Mathlib.Algebra.BigOperators.Pi

/-!
# Diagonal weights in the signed permutation group

The diagonal involutions admit a common eigenvector. A nontrivial weight
of a representation excluding rank-two sign is fixed by every unsigned
transposition that stabilizes the weight.
-/

noncomputable section

open scoped BigOperators

namespace Langlands.RealCoveringGroups

open Equiv

variable {I V : Type*} [DecidableEq I] [AddCommGroup V] [Module ℂ V]

section CommutingInvolutions

theorem exists_common_sign_eigenvector_on_finset [Nontrivial V] (T : I → Module.End ℂ V)
    (hsq : ∀ i, T i * T i = 1) (hcomm : ∀ i j, Commute (T i) (T j)) (s : Finset I) :
    ∃ v : V, v ≠ 0 ∧ ∀ i ∈ s, T i v = v ∨ T i v = -v := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact ⟨v, hv, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨v, hv, h⟩ := ih
    by_cases he : T i v = v
    · exact ⟨v, hv, fun j hj ↦
        (Finset.mem_insert.mp hj).elim (fun e ↦ e ▸ Or.inl he) (h j)⟩
    let w := T i v - v
    refine ⟨w, sub_ne_zero.mpr he, fun j hj ↦ ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · right
      dsimp [w]
      rw [map_sub, ← Module.End.mul_apply, hsq, Module.End.one_apply, neg_sub]
    · have hc : T j (T i v) = T i (T j v) :=
        DFunLike.congr_fun (hcomm j i).eq v
      rcases h j hj with hp | hn
      · left
        dsimp [w]
        rw [map_sub, hc, hp]
      · right
        dsimp [w]
        rw [map_sub, hc, hn, map_neg, neg_sub, neg_sub_neg]

end CommutingInvolutions

section SignedWeights

variable [Fintype I]

local notation "D" => (SemidirectProduct.inl (φ := coordinateSignAction I))
local notation "U" => (SemidirectProduct.inr (φ := coordinateSignAction I))

omit [Fintype I] in
theorem subsetSign_flip (i : I) (S : Finset I) :
    subsetSign (Pi.mulSingle i (-1 : ℤˣ)) S = if i ∈ S then -1 else 1 := by
  classical
  unfold subsetSign
  by_cases hi : i ∈ S
  · rw [if_pos hi, Finset.prod_eq_single_of_mem i hi]
    · simp
    · intro j _ hji
      simp [Pi.mulSingle_eq_of_ne hji]
  · rw [if_neg hi]
    apply Finset.prod_eq_one
    intro j hj
    have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
    simp [Pi.mulSingle_eq_of_ne hji]

/-- A nonzero representation of the signed permutation group has a
nonzero diagonal weight vector with character indexed by a subset. -/
theorem exists_signedSubset_weight (ρ : Representation ℂ (SignedPermutation I) V)
    [Nontrivial V] :
    ∃ S : Finset I, ∃ v : V, v ≠ 0 ∧ ∀ ε, ρ (D ε) v = subsetSign ε S • v := by
  classical
  let T (i : I) := ρ (D (Pi.mulSingle i (-1 : ℤˣ)))
  have hsq (i : I) : T i * T i = 1 := by
    dsimp [T]
    rw [← map_mul, ← map_mul, ← Pi.mulSingle_mul, neg_mul_neg, one_mul,
      Pi.mulSingle_one, map_one, map_one]
  have hcomm (i j : I) : Commute (T i) (T j) :=
    ((Commute.all (Pi.mulSingle i (-1 : ℤˣ)) (Pi.mulSingle j (-1 : ℤˣ))).map D).map ρ
  obtain ⟨v, hv, h⟩ := exists_common_sign_eigenvector_on_finset T hsq hcomm Finset.univ
  let S := Finset.univ.filter (fun i ↦ T i v = -v)
  refine ⟨S, v, hv, ?_⟩
  have hgen (i : I) (u : ℤˣ) : ρ (D (Pi.mulSingle i u)) v = subsetSign (Pi.mulSingle i u) S • v := by
    rcases Int.units_eq_one_or u with rfl | rfl
    · simp
    · rw [subsetSign_flip]
      by_cases hi : T i v = -v
      · rw [if_pos (by simpa [S] using hi), neg_one_smul]
        exact hi
      · rw [if_neg (by simpa [S] using hi), one_smul]
        exact (h i (Finset.mem_univ _)).resolve_right hi
  intro ε
  have hp (s : Finset I) : ρ (D (∏ i ∈ s, Pi.mulSingle i (ε i))) v =
      subsetSign (∏ i ∈ s, Pi.mulSingle i (ε i)) S • v := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, map_mul, map_mul, Module.End.mul_apply, ih,
        map_smul, hgen, subsetSign_mul, smul_smul, mul_comm]
  rw [← Finset.univ_prod_mulSingle ε]
  exact hp _

omit [DecidableEq I] [Fintype I] in
private theorem signedWeight_permute (ρ : Representation ℂ (SignedPermutation I) V)
    {v : V} {S : Finset I} (hv : ∀ ε, ρ (D ε) v = subsetSign ε S • v)
    (p : Perm I) (ε : I → ℤˣ) :
    ρ (D ε) (ρ (U p) v) = subsetSign ε (S.map p.toEmbedding) • ρ (U p) v := by
  have he : D ε * U p = U p * D (coordinateSignAction I p⁻¹ ε) := by
    rw [SemidirectProduct.inl_aut, inv_inv, ← mul_assoc, ← mul_assoc,
      ← map_mul, mul_inv_cancel, map_one, one_mul]
  rw [← Module.End.mul_apply, ← map_mul, he, map_mul, Module.End.mul_apply, hv,
    map_smul, subsetSign_permute]
  rfl

omit [Fintype I] in
private theorem swap_preserves_subset {S : Finset I} {a b : I} (h : a ∈ S ↔ b ∈ S) :
    S.map (swap a b).toEmbedding = S := by
  ext x
  rw [Finset.mem_map_equiv, symm_swap]
  by_cases ha : x = a
  · subst x
    simpa using h.symm
  by_cases hb : x = b
  · subst x
    simpa using h
  rw [swap_apply_of_ne_of_ne ha hb]

omit [Fintype I] in
private theorem eq_of_neg_eq_neg_of_scalar {w : V} (z : ℂ) (hz : z ≠ 0)
    (h : z • w = - (z • w)) : w = 0 := by
  have h' : z • w = z • (-w) := by simpa only [smul_neg] using h
  have he : w = -w := smul_right_injective V hz h'
  have hz₂ : (2 : ℂ) • w = 0 := by
    rw [two_smul]
    exact (congrArg (· + w) he).trans (neg_add_cancel w)
  exact (smul_eq_zero.mp hz₂).resolve_left (by norm_num)

omit [Fintype I] in
/-- For a weight indexed by a proper nonempty subset, exclusion of
three-coordinate sign forces its unsigned stabilizer transpositions to
act trivially on the weight space. -/
theorem signedWeight_swap_eq_self (ρ : Representation ℂ (SignedPermutation I) V)
    (h : ExcludesTripleSign (ρ.comp U)) {v : V} {S : Finset I}
    (hv : ∀ ε, ρ (D ε) v = subsetSign ε S • v)
    {a b c : I} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hs : a ∈ S ↔ b ∈ S) (hd : ¬ (a ∈ S ↔ c ∈ S)) :
    ρ (U (swap a b)) v = v := by
  let t := U (swap a b)
  let w := ρ t v - v
  have hw : ∀ ε, ρ (D ε) w = subsetSign ε S • w := by
    intro ε
    dsimp [w, t]
    rw [map_sub, signedWeight_permute ρ hv, swap_preserves_subset hs, hv, smul_sub]
  have htw : (ρ.comp U) (swap a b) w = -w := by
    change ρ t w = -w
    dsimp [w]
    rw [map_sub, ← Module.End.mul_apply, ← map_mul,
      show t * t = 1 by simp [t, ← map_mul, swap_mul_self],
      map_one, Module.End.one_apply, neg_sub]
  have hsum := h.swap_add_swap hab hac hbc htw
  let ε : I → ℤˣ := Pi.mulSingle c (-1 : ℤˣ)
  let z := subsetSign ε S
  have hs₁ : subsetSign ε (S.map (swap a c).toEmbedding) = -z := by
    dsimp [ε, z]
    simp only [subsetSign_flip, Finset.mem_map_equiv, symm_swap, swap_apply_right]
    by_cases ha : a ∈ S <;> by_cases hc : c ∈ S <;> simp_all
  have hs₂ : subsetSign ε (S.map (swap b c).toEmbedding) = -z := by
    dsimp [ε, z]
    simp only [subsetSign_flip, Finset.mem_map_equiv, symm_swap, swap_apply_right]
    by_cases hb : b ∈ S <;> by_cases hc : c ∈ S <;> simp_all
  change ρ (U (swap a c)) w + ρ (U (swap b c)) w = w at hsum
  have he := congrArg (ρ (D ε)) hsum
  rw [map_add, signedWeight_permute ρ hw, signedWeight_permute ρ hw, hw,
    hs₁, hs₂, ← smul_add, hsum, neg_smul] at he
  exact sub_eq_zero.mp (eq_of_neg_eq_neg_of_scalar z (subsetSign_ne_zero ε S) he.symm)


private theorem signedWeight_perm_eq_self (ρ : Representation ℂ (SignedPermutation I) V)
    {v : V} {S : Finset I}
    (ht : ∀ a b : I, (a ∈ S ↔ b ∈ S) → ρ (U (swap a b)) v = v)
    (p : Perm I) (hp : S.map p.toEmbedding = S) :
    ρ (U p) v = v := by
  generalize hn : p.support.card = n
  induction n using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases he : p = 1
    · simp [he]
    obtain ⟨a, ha⟩ : ∃ a, p a ≠ a := by
      by_contra! h
      exact he (Perm.ext h)
    let s := swap a (p a)
    let q := s * p
    have hs : S.map s.toEmbedding = S := by
      apply swap_preserves_subset
      nth_rw 2 [← hp]
      rw [Finset.mem_map_equiv, symm_apply_apply]
    have hq : S.map q.toEmbedding = S := by
      change S.map (p.toEmbedding.trans s.toEmbedding) = S
      rw [← Finset.map_map, hp, hs]
    have hsub : q.support ⊂ p.support := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨fun i hi ↦ Perm.mem_support.mpr
        (Perm.ne_and_ne_of_swap_mul_apply_ne_self (Perm.mem_support.mp hi)).1, ?_⟩
      intro h
      have hm := Perm.mem_support.mpr ha
      rw [← h, Perm.mem_support] at hm
      exact hm (swap_apply_right a (p a))
    have hqv := ih _ (hn ▸ Finset.card_lt_card hsub) q hq rfl
    have hsvp : ρ (U s) v = v := ht a (p a) (by
      nth_rw 2 [← hp]
      rw [Finset.mem_map_equiv, symm_apply_apply])
    have hqp : s * q = p := by simp [q, s, ← mul_assoc, swap_mul_self]
    rw [← hqp, map_mul, map_mul, Module.End.mul_apply, hqv, hsvp]

private theorem signedWeight_equiv_subset (ρ : Representation ℂ (SignedPermutation I) V)
    [Representation.IsIrreducible ρ] {v : V} {S : Finset I} (hv₀ : v ≠ 0)
    (hv : ∀ ε, ρ (D ε) v = subsetSign ε S • v)
    (ht : ∀ a b : I, (a ∈ S ↔ b ∈ S) → ρ (U (swap a b)) v = v) :
    Nonempty (ρ.Equiv (signedSubsetRepresentation (ι := I) S.card)) := by
  classical
  let k := S.card
  let B : Set.powersetCard I k := ⟨S, rfl⟩
  have htrans (A : Set.powersetCard I k) : ∃ p : Perm I, S.map p.toEmbedding = A.1 :=
    Perm.exists_map_finset_eq S A.1 A.2.symm
  choose σ hσ using htrans
  let u (A : Set.powersetCard I k) := ρ (U (σ A)) v
  have hu (p q : Perm I) (hpq : S.map p.toEmbedding = S.map q.toEmbedding) :
      ρ (U p) v = ρ (U q) v := by
    have he : S.map (p⁻¹ * q).toEmbedding = S := by
      change S.map (q.toEmbedding.trans p.symm.toEmbedding) = S
      rw [← Finset.map_map, ← hpq, Finset.map_map]
      simp
    have hv' := signedWeight_perm_eq_self ρ ht (p⁻¹ * q) he
    have hh := congrArg (ρ (U p)) hv'
    rw [← Module.End.mul_apply, ← map_mul, ← map_mul, mul_inv_cancel_left] at hh
    exact hh.symm
  have huB : u B = v := by
    have he := hu (σ B) 1 (by rw [hσ]; exact Finset.map_refl.symm)
    simpa using he
  have hperm (p : Perm I) (A : Set.powersetCard I k) :
      ρ (U p) (u A) = u (subsetPermutation k p A) := by
    dsimp only [u]
    rw [← Module.End.mul_apply, ← map_mul, ← map_mul]
    apply hu
    change S.map ((σ A).toEmbedding.trans p.toEmbedding) = _
    rw [← Finset.map_map, hσ, hσ]
    rfl
  have hdiag (ε : I → ℤˣ) (A : Set.powersetCard I k) :
      ρ (D ε) (u A) = subsetSign ε A.1 • u A := by
    dsimp only [u]
    rw [signedWeight_permute ρ hv, hσ]
  let F : (signedSubsetRepresentation (ι := I) k).IntertwiningMap ρ :=
    { toLinearMap :=
        { toFun := fun f ↦ ∑ A, f A • u A
          map_add' := by intro f g; simp [add_smul, Finset.sum_add_distrib]
          map_smul' := by intro r f; simp [Finset.smul_sum, smul_smul] }
      isIntertwining' := fun g ↦ by
        apply LinearMap.ext
        intro f
        change (∑ A, (subsetSign g.left A.1 * f ((subsetPermutation k g.right).symm A)) • u A) =
          ρ g (∑ A, f A • u A)
        rw [map_sum]
        have he (A : Set.powersetCard I k) :
            ρ g (u A) = subsetSign g.left (subsetPermutation k g.right A).1 •
              u (subsetPermutation k g.right A) := by
          nth_rw 1 [← SemidirectProduct.inl_left_mul_inr_right g]
          rw [map_mul, Module.End.mul_apply, hperm, hdiag]
        simp only [map_smul, he, smul_smul]
        rw [← Equiv.sum_comp (subsetPermutation k g.right)
          (fun A ↦ (subsetSign g.left A.1 * f ((subsetPermutation k g.right).symm A)) • u A)]
        simp only [symm_apply_apply, mul_comm] }
  have hF : F ≠ 0 := by
    intro he
    have he' := DFunLike.congr_fun he (Pi.single (M := fun _ : Set.powersetCard I k ↦ ℂ) B 1)
    change (∑ A, Pi.single (M := fun _ : Set.powersetCard I k ↦ ℂ) B 1 A • u A) = 0 at he'
    apply hv₀
    simpa [Pi.single_apply, huB] using he'
  let : Representation.IsIrreducible (signedSubsetRepresentation (ι := I) k) :=
    signedSubsetRepresentation_irreducible k (Finset.card_le_univ S)
  exact ⟨(F.ofBijective ((Representation.IsIrreducible.bijective_or_eq_zero F).resolve_right hF)).symm⟩

omit [DecidableEq I] [Fintype I] in
private theorem signedWeight_factor (ρ : Representation ℂ (SignedPermutation I) V)
    [Representation.IsIrreducible ρ] {v : V} {S : Finset I} (hv₀ : v ≠ 0)
    (hv : ∀ ε, ρ (D ε) v = subsetSign ε S • v)
    (hS : ∀ p : Perm I, S.map p.toEmbedding = S) :
    ∀ (ε : I → ℤˣ) (w : V), ρ (D ε) w = subsetSign ε S • w := by
  let L : Subrepresentation ρ :=
    { toSubmodule := ⨅ ε : I → ℤˣ, LinearMap.ker (ρ (D ε) - subsetSign ε S • LinearMap.id)
      apply_mem_toSubmodule := by
        intro g w hw
        have hw' (ε : I → ℤˣ) : ρ (D ε) w = subsetSign ε S • w :=
          sub_eq_zero.mp ((Submodule.mem_iInf _).mp hw ε)
        apply (Submodule.mem_iInf _).mpr
        intro ε
        apply sub_eq_zero.mpr
        change ρ (D ε) (ρ g w) = subsetSign ε S • ρ g w
        nth_rw 1 [← SemidirectProduct.inl_left_mul_inr_right g]
        rw [map_mul, Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
          mul_comm ε g.left, map_mul, map_mul, Module.End.mul_apply,
          signedWeight_permute ρ hw', hS, map_smul]
        rw [← Module.End.mul_apply, ← map_mul, SemidirectProduct.inl_left_mul_inr_right] }
  have hL : L ≠ ⊥ := by
    intro he
    have hmem : v ∈ L.toSubmodule := (Submodule.mem_iInf _).mpr fun ε ↦ sub_eq_zero.mpr (hv ε)
    rw [he] at hmem
    exact hv₀ hmem
  have htop : L = ⊤ := (eq_bot_or_eq_top L).resolve_left hL
  intro ε w
  have hm : w ∈ L.toSubmodule := by rw [htop]; trivial
  exact sub_eq_zero.mp ((Submodule.mem_iInf _).mp hm ε)

/-- Under the three-coordinate sign condition, an irreducible signed
permutation representation either has constant diagonal character or is
a signed subset representation.

Blueprint: unitary_shimura.petite_signed_permutation_group
-/
theorem signedPermutation_constant_weight_or_subset
    (ρ : Representation ℂ (SignedPermutation I) V) [Representation.IsIrreducible ρ]
    (h : ExcludesTripleSign (ρ.comp U)) :
    (∃ S : Finset I, (S = ∅ ∨ S = Finset.univ) ∧
      ∀ (ε : I → ℤˣ) (v : V), ρ (D ε) v = subsetSign ε S • v) ∨
      ∃ k : ℕ, 0 < k ∧ k < Fintype.card I ∧
        Nonempty (ρ.Equiv (signedSubsetRepresentation (ι := I) k)) := by
  classical
  let : Nontrivial V := by
    by_contra! hn
    let : Subsingleton V := hn
    exact bot_ne_top (Subrepresentation.toSubmodule_injective
      (Subsingleton.elim (⊥ : Submodule ℂ V) ⊤) : (⊥ : Subrepresentation ρ) = ⊤)
  obtain ⟨S, v, hv₀, hv⟩ := exists_signedSubset_weight ρ
  by_cases hS : S = ∅ ∨ S = Finset.univ
  · exact Or.inl ⟨S, hS, signedWeight_factor ρ hv₀ hv
      (fun p ↦ by rcases hS with rfl | rfl <;> simp)⟩
  push Not at hS
  have hex : ∃ a, a ∈ S := hS.1
  have hnot : ∃ b, b ∉ S := by
    by_contra! he
    exact hS.2 (Finset.eq_univ_iff_forall.mpr he)
  refine Or.inr ⟨S.card, Finset.card_pos.mpr hex, ?_, signedWeight_equiv_subset ρ hv₀ hv ?_⟩
  · rw [← Finset.card_univ]
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hS.2⟩)
  · intro a b hab
    by_cases he : a = b
    · subst b
      rw [swap_self, show Equiv.refl I = (1 : Perm I) from rfl, map_one, map_one,
        Module.End.one_apply]
    have hc : ∃ c, ¬ (a ∈ S ↔ c ∈ S) := by
      by_cases ha : a ∈ S
      · obtain ⟨c, hc⟩ := hnot
        exact ⟨c, fun hh ↦ hc (hh.mp ha)⟩
      · obtain ⟨c, hc⟩ := hex
        exact ⟨c, fun hh ↦ ha (hh.mpr hc)⟩
    obtain ⟨c, hc⟩ := hc
    exact signedWeight_swap_eq_self ρ h hv he (fun e ↦ hc (e ▸ Iff.rfl))
      (fun e ↦ hc (e ▸ hab)) hab hc



/-- An irreducible representation of the signed permutation group which
excludes the two coordinate rank-two signs is an inflated two-row
representation or a signed subset representation.

Blueprint: unitary_shimura.petite_signed_permutation_group
-/
theorem signedPermutation_trivial_or_twoRow_or_subset
    (ρ : Representation ℂ (SignedPermutation I) V) [Representation.IsIrreducible ρ]
    (h₃ : ExcludesTripleSign (ρ.comp U))
    (h₂ : ∀ ⦃a b : I⦄, a ≠ b → ∀ ⦃v : V⦄,
      ρ (U (swap a b)) v = -v → ρ (D (Pi.mulSingle b (-1 : ℤˣ))) v = -v → v = 0) :
    Nonempty (ρ.Equiv (Representation.trivial ℂ (SignedPermutation I) ℂ)) ∨
      (∃ j, 2 * (j + 1) ≤ Fintype.card I ∧ Nonempty (Representation.Equiv ρ
        ((twoRowDeletionKernel (ι := I) j).toRepresentation.comp SemidirectProduct.rightHom))) ∨
      ∃ k, k ≤ Fintype.card I ∧ Nonempty (ρ.Equiv (signedSubsetRepresentation (ι := I) k)) := by
  classical
  rcases signedPermutation_constant_weight_or_subset ρ h₃ with ⟨S, hS, h⟩ | ⟨k, _, hk, he⟩
  · rcases hS with rfl | rfl
    · have he : ρ = (ρ.comp U).comp SemidirectProduct.rightHom := by
        ext g v
        change ρ g v = ρ (U g.right) v
        nth_rw 1 [← SemidirectProduct.inl_left_mul_inr_right g]
        rw [map_mul, Module.End.mul_apply, h]
        simp [subsetSign]
      let : Representation.IsIrreducible (ρ.comp U) := by
        apply (irreducible_comp_surjective_iff SemidirectProduct.rightHom
          (show Function.Surjective (SemidirectProduct.rightHom :
            SignedPermutation I →* Perm I) from fun p ↦ ⟨U p, rfl⟩) (ρ.comp U)).mp
        rw [← he]
        infer_instance
      rcases h₃.trivial_or_twoRow with htriv | ⟨j, hj, ⟨e⟩⟩
      · left
        obtain ⟨e⟩ := htriv
        refine ⟨Representation.Equiv.mk e.toLinearEquiv (fun g ↦ ?_)⟩
        rw [show ρ g = ρ (U g.right) from DFunLike.congr_fun he g]
        exact e.isIntertwining' g.right
      · exact Or.inr (Or.inl ⟨j, hj, ⟨Representation.Equiv.mk e.toLinearEquiv (fun g ↦ by
          rw [show ρ g = ρ (U g.right) from DFunLike.congr_fun he g]
          exact e.isIntertwining' g.right)⟩⟩)
    · let : Nontrivial V := by
        by_contra! hn
        let : Subsingleton V := hn
        exact bot_ne_top (Subrepresentation.toSubmodule_injective
          (Subsingleton.elim (⊥ : Submodule ℂ V) ⊤) : (⊥ : Subrepresentation ρ) = ⊤)
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      refine Or.inr (Or.inr ⟨_, Finset.card_le_univ _, signedWeight_equiv_subset ρ hv
        (fun ε ↦ h ε v) (fun a b _ ↦ ?_)⟩)
      by_cases hab : a = b
      · subst b
        rw [swap_self, show Equiv.refl I = (1 : Perm I) from rfl, map_one, map_one,
          Module.End.one_apply]
      let s := U (swap a b)
      let w := ρ s v - v
      have hs : ρ s w = -w := by
        dsimp only [w]
        rw [map_sub, ← Module.End.mul_apply, ← map_mul,
          show s * s = 1 by simp [s, ← map_mul, swap_mul_self],
          map_one, Module.End.one_apply, neg_sub]
      have hd : ρ (D (Pi.mulSingle b (-1 : ℤˣ))) w = -w := by
        rw [h, subsetSign_flip, if_pos (Finset.mem_univ _), neg_one_smul]
      exact sub_eq_zero.mp (h₂ hab hs hd)
  · exact Or.inr (Or.inr ⟨k, hk.le, he⟩)


end SignedWeights

end Langlands.RealCoveringGroups
