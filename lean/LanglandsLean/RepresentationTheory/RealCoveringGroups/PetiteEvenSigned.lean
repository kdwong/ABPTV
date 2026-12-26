import LanglandsLean.RepresentationTheory.RealCoveringGroups.EvenSignedSubsetRepresentations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteWeylComparison
import Mathlib.RepresentationTheory.Coinduced

/-!
# Petite representations of the even signed permutation group

Coinduction to the full signed group preserves the exclusion of sign on
a coordinate triple. An odd change of signs commuting with the triple
is given by reversing all three signs in rank three, or by reversing
one sign outside the triple in larger rank.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

open Equiv

variable {I V : Type*} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℂ V]

local notation "G" => SignedPermutation I
local notation "H" => evenSignedPermutation (ι := I)
local notation "D" => (SemidirectProduct.inl (φ := coordinateSignAction I))
local notation "U" => (SemidirectProduct.inr (φ := coordinateSignAction I))
local notation "χ" => (totalCoordinateSign (ι := I))

/-- The unsigned permutations, regarded as elements of the even signed group. -/
def evenSignedUnsigned : Perm I →* H :=
  MonoidHom.codRestrict U H (fun p ↦ by change subsetSign (1 : I → ℤˣ) Finset.univ = 1; simp)

omit [Fintype I] in
private theorem odd_flip_commutes (d a b : I) (hda : d ≠ a) (hdb : d ≠ b) :
    Commute (D (Pi.mulSingle d (-1 : ℤˣ))) (U (swap a b)) := by
  rw [Commute, SemiconjBy]
  have he : coordinateSignAction I (swap a b) (Pi.mulSingle d (-1 : ℤˣ)) =
      Pi.mulSingle d (-1 : ℤˣ) := by
    funext i
    change (Pi.mulSingle d (-1 : ℤˣ) : I → ℤˣ) ((swap a b).symm i) =
      (Pi.mulSingle d (-1 : ℤˣ) : I → ℤˣ) i
    have hd : swap a b d = d := swap_apply_of_ne_of_ne hda hdb
    have hi : (swap a b).symm i = d ↔ i = d := by
      rw [symm_apply_eq, hd]
    simp only [Pi.mulSingle_apply, hi]
  have h := SemidirectProduct.inl_aut (φ := coordinateSignAction I)
    (swap a b) (Pi.mulSingle d (-1 : ℤˣ))
  rw [he] at h
  calc
    _ = _ := congrArg (· * U (swap a b)) h
    _ = _ := by rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]

private theorem coind_excludesTripleSign (ρ : Representation ℂ H V)
    (h : ExcludesTripleSign (ρ.comp (evenSignedUnsigned (I := I))))
    {a b c : I} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (t : G) (hχ : χ t = -1) (ht₁ : Commute t (U (swap a b)))
    (ht₂ : Commute t (U (swap a c))) :
    ExcludesTripleSign ((Representation.coind (Subgroup.subtype H) ρ).comp U) := by
  apply excludesTripleSign_of_single_triple _ hab hac hbc
  intro f hf₁ hf₂
  have eval₁ (g : G) : f.1 (g * U (swap a b)) = -(f.1 g) := by
    exact congrFun (congrArg Subtype.val hf₁) g
  have eval₂ (g : G) : f.1 (g * U (swap a c)) = -(f.1 g) := by
    exact congrFun (congrArg Subtype.val hf₂) g
  have hfe (g : H) (x : G) : f.1 ((g : G) * x) = ρ g (f.1 x) := f.2 g x
  have hz (x : G) (hx₁ : Commute x (U (swap a b))) (hx₂ : Commute x (U (swap a c))) :
      f.1 x = 0 := by
    apply h hab hac hbc
    · change ρ (evenSignedUnsigned (swap a b)) (f.1 x) = -f.1 x
      rw [← hfe]
      change f.1 (U (swap a b) * x) = -f.1 x
      rw [← hx₁.eq, eval₁]
    · change ρ (evenSignedUnsigned (swap a c)) (f.1 x) = -f.1 x
      rw [← hfe]
      change f.1 (U (swap a c) * x) = -f.1 x
      rw [← hx₂.eq, eval₂]
  have h1 : f.1 1 = 0 := hz 1 (Commute.one_left _) (Commute.one_left _)
  have ht : f.1 t = 0 := hz t ht₁ ht₂
  apply Subtype.ext
  funext g
  change f.1 g = 0
  rcases totalCoordinateSign_one_or_neg g with hg | hg
  · let x : H := ⟨g, hg⟩
    rw [show g = (x : G) * 1 by simp [x], hfe, h1, map_zero]
  · have hx : g * t⁻¹ ∈ H := by
      change χ (g * t⁻¹) = 1
      rw [← mul_left_inj' (show χ t ≠ 0 by rw [hχ]; norm_num), ← map_mul,
        inv_mul_cancel_right, one_mul, hg, hχ]
    let x : H := ⟨g * t⁻¹, hx⟩
    rw [show g = (x : G) * t by simp [x], hfe, ht, map_zero]

private theorem exists_odd_sign_commuting_triple (a b c : I) :
    (3 ≤ Fintype.card I) → ∃ t : G, χ t = -1 ∧
      Commute t (U (swap a b)) ∧ Commute t (U (swap a c)) := by
  intro hcard
  by_cases h₃ : Fintype.card I = 3
  · let d : I → ℤˣ := fun _ ↦ -1
    have hχ : χ (D d) = -1 := by
      change subsetSign d Finset.univ = -1
      norm_num [subsetSign, d, h₃]
    have h (π : Perm I) : Commute (D d) (U π) := by
      have hp := SemidirectProduct.inl_aut (φ := coordinateSignAction I) π d
      have hf : coordinateSignAction I π d = d := by
        funext j
        rfl
      rw [hf] at hp
      change D d * U π = U π * D d
      have he := congrArg (· * U π) hp
      simpa only [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one] using he
    exact ⟨D d, hχ, h _, h _⟩
  · have hex : ∃ d : I, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
      by_contra! hx
      have hle : (Finset.univ : Finset I) ⊆ {a, b, c} := by
        intro d _
        simp only [Finset.mem_insert, Finset.mem_singleton]
        tauto
      have h₁ := Finset.card_le_card hle
      have h₂ : ({a, b, c} : Finset I).card ≤ 3 := Finset.card_le_three
      rw [Finset.card_univ] at h₁
      omega
    obtain ⟨d, hda, hdb, hdc⟩ := hex
    let t : G := D (Pi.mulSingle d (-1 : ℤˣ))
    have hχ : χ t = -1 := by
      change subsetSign (Pi.mulSingle d (-1 : ℤˣ)) Finset.univ = -1
      rw [subsetSign_flip, if_pos (Finset.mem_univ _)]
    exact ⟨t, hχ, odd_flip_commutes d a b hda hdb, odd_flip_commutes d a c hda hdc⟩

omit [DecidableEq I] in
open scoped MonoidAlgebra in
private theorem coind_has_simple_quotient_on_restriction (ρ : Representation ℂ H V)
    [Representation.IsIrreducible ρ] :
    ∃ L : Subrepresentation (Representation.coind (Subgroup.subtype H) ρ),
      Representation.IsIrreducible (k := ℂ) (V := L.toSubmodule) L.toRepresentation ∧
      ∃ f : Representation.IntertwiningMap (L.toRepresentation.comp (Subgroup.subtype H)) ρ,
        f ≠ 0 ∧ Function.Surjective f := by
  classical
  let : Nontrivial V := by
    by_contra! hn
    let : Subsingleton V := hn
    exact bot_ne_top (Subrepresentation.toSubmodule_injective
      (Subsingleton.elim (⊥ : Submodule ℂ V) ⊤) : (⊥ : Subrepresentation ρ) = ⊤)
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let z : G → V := fun g ↦ if hg : g ∈ H then ρ ⟨g, hg⟩ v else 0
  have hz : z ∈ Representation.coindV (Subgroup.subtype H) ρ := by
    intro g x
    by_cases hx : x ∈ H
    · have hgx := Subgroup.mul_mem H g.2 hx
      change z ((g : G) * x) = ρ g (z x)
      simp only [z, dif_pos hx, dif_pos hgx]
      exact DFunLike.congr_fun (map_mul ρ g ⟨x, hx⟩) v
    · have hgx : (g : G) * x ∉ H := by
        intro hm
        apply hx
        simpa using Subgroup.mul_mem H (Subgroup.inv_mem H g.2) hm
      change z ((g : G) * x) = ρ g (z x)
      rw [show z ((g : G) * x) = 0 from dif_neg hgx, show z x = 0 from dif_neg hx, map_zero]
  have hz₀ : (⟨z, hz⟩ : Representation.coindV (Subgroup.subtype H) ρ) ≠ 0 := by
    intro he
    have hh := congrFun (congrArg Subtype.val he) (1 : G)
    change z 1 = 0 at hh
    rw [show z 1 = ρ 1 v from dif_pos (Subgroup.one_mem H), map_one, Module.End.one_apply] at hh
    exact hv hh
  let R := Representation.coind (Subgroup.subtype H) ρ
  let : AddCommGroup R.asModule := R.instAddCommGroupAsModule
  let : Nontrivial R.asModule := ⟨⟨_, 0, hz₀⟩⟩
  let : Finite ℤˣ := Finite.of_surjective (fun b : Bool ↦ if b then -1 else 1) (fun u ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩)
  let e : G ≃ (I → ℤˣ) × Perm I := SemidirectProduct.equivProd
  let : Finite G := Finite.of_injective e e.injective
  let : NeZero (Nat.card G : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr (Nat.card_pos (α := G)).ne'⟩
  obtain ⟨S, hS⟩ := IsSemisimpleModule.exists_simple_submodule ℂ[G] R.asModule
  let L := Subrepresentation.subrepresentationSubmoduleOrderIso.symm S
  have hirr : Representation.IsIrreducible (k := ℂ) (V := L.toSubmodule) L.toRepresentation := by
    apply (Representation.irreducible_iff_isSimpleModule_asModule _).mpr
    let : AddCommGroup L.toRepresentation.asModule := L.toRepresentation.instAddCommGroupAsModule
    let e : L.toRepresentation.asModule ≃ₗ[ℂ[G]] ↥S :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩
        invFun := fun x ↦ ⟨x.1, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun r x ↦ by
          apply Subtype.ext
          change (r • x : L.toRepresentation.asModule).1 = r • (show R.asModule from x.1)
          induction r using MonoidAlgebra.induction_linear with
          | zero =>
            have hz : ((0 : ℂ[G]) • x).1 = (0 : R.asModule) :=
              congrArg (fun y : L.toRepresentation.asModule ↦ y.1) (zero_smul (ℂ[G]) x)
            exact hz.trans (zero_smul (ℂ[G]) (show R.asModule from x.1)).symm
          | add r s hr hs =>
            rw [add_smul]
            change (show R.asModule from (r • x).1) + (show R.asModule from (s • x).1) =
              (r + s) • (show R.asModule from x.1)
            rw [hr, hs, add_smul]
          | single g a =>
            rw [Representation.single_smul, Representation.single_smul]
            rfl }
    let : IsSimpleModule ℂ[G] ↥S := hS
    exact IsSimpleModule.congr e
  let f : Representation.IntertwiningMap (L.toRepresentation.comp (Subgroup.subtype H)) ρ :=
    { toLinearMap :=
        { toFun := fun w ↦ w.1.1 1
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      isIntertwining' := fun g ↦ LinearMap.ext fun w ↦ by
        change w.1.1 (1 * (g : G)) = ρ g (w.1.1 1)
        rw [one_mul]
        have he := w.1.2 g 1
        rw [mul_one] at he
        exact he }
  have hf : f ≠ 0 := by
    intro he
    obtain ⟨u, hu, hu₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      ((isSimpleModule_iff_isAtom (m := S)).mp hS).1
    let w : L.toSubmodule := ⟨u, hu⟩
    apply hu₀
    change (show R.asModule from w.1) = 0
    apply Subtype.ext
    funext g
    change w.1.1 g = 0
    have hh := DFunLike.congr_fun he (L.toRepresentation g (show L.toSubmodule from w))
    change w.1.1 (1 * g) = 0 at hh
    rw [one_mul] at hh
    exact hh
  have hrange : f.range ≠ ⊥ := by
    intro he
    apply hf
    apply DFunLike.ext
    intro w
    have hw : f w ∈ f.range.toSubmodule := ⟨w, rfl⟩
    rw [he] at hw
    exact hw
  have htop : f.range = ⊤ := (eq_bot_or_eq_top f.range).resolve_left hrange
  have hsurj : Function.Surjective f := by
    intro v
    change v ∈ f.range.toSubmodule
    rw [htop]
    trivial
  exact ⟨L, hirr, f, hf, hsurj⟩


omit [DecidableEq I] in
private theorem evenSigned_inflate (ρ : Representation ℂ H V)
    (h : ∀ (ε : I → ℤˣ) (he : D ε ∈ H) (v : V), ρ ⟨D ε, he⟩ v = v) :
    ρ = (ρ.comp (evenSignedUnsigned (I := I))).comp
      (SemidirectProduct.rightHom.comp (Subgroup.subtype H)) := by
  ext g v
  change ρ g v = ρ (evenSignedUnsigned (g : G).right) v
  let d : H := ⟨D (g : G).left, g.2⟩
  have hg : d * evenSignedUnsigned (g : G).right = g := by
    apply Subtype.ext
    exact SemidirectProduct.inl_left_mul_inr_right (g : G)
  calc
    ρ g v = ρ d (ρ (evenSignedUnsigned (g : G).right) v) := by
      rw [← Module.End.mul_apply, ← map_mul, hg]
    _ = _ := h _ _ _

set_option maxHeartbeats 700000 in
omit [DecidableEq I] in
private theorem evenSigned_quotient_of_subset (ρ : Representation ℂ H V)
    [Representation.IsIrreducible ρ] [Nonempty I] {k : ℕ} (hk : k ≤ Fintype.card I)
    (f : Representation.IntertwiningMap
      ((signedSubsetRepresentation (ι := I) k).comp (Subgroup.subtype H)) ρ) (hf : f ≠ 0) :
    (2 * k ≠ Fintype.card I ∧ Nonempty
      (Representation.Equiv ρ ((signedSubsetRepresentation (ι := I) k).comp (Subgroup.subtype H)))) ∨
    ∃ (h : 2 * k = Fintype.card I) (s : ℂ), (s = 1 ∨ s = -1) ∧
      Nonempty (ρ.Equiv (evenSignedSubsetEigenspace (ι := I) k h s).toRepresentation) := by
  by_cases he : 2 * k = Fintype.card I
  · right
    let L (s : ℂ) := evenSignedSubsetEigenspace (ι := I) k he s
    let F (s : ℂ) : (L s).toRepresentation.IntertwiningMap ρ :=
      { toLinearMap := f.toLinearMap.comp (L s).toSubmodule.subtype
        isIntertwining' := fun g ↦ LinearMap.ext fun v ↦
          DFunLike.congr_fun (f.isIntertwining' g) (v : Set.powersetCard I k → ℂ) }
    have hne : F 1 ≠ 0 ∨ F (-1) ≠ 0 := by
      by_contra! h
      apply hf
      apply DFunLike.ext
      intro v
      have hv : v ∈ (L 1 ⊔ L (-1)).toSubmodule := by
        rw [(evenSignedSubsetEigenspaces_inf_sup (ι := I) k he).2]
        trivial
      change v ∈ (L 1).toSubmodule ⊔ (L (-1)).toSubmodule at hv
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hv
      have ha' : f a = 0 := DFunLike.congr_fun h.1 ⟨a, ha⟩
      have hb' : f b = 0 := DFunLike.congr_fun h.2 ⟨b, hb⟩
      simp [ha', hb']
    rcases hne with hn | hn
    · let : Representation.IsIrreducible (L 1).toRepresentation :=
        evenSignedSubsetEigenspace_irreducible k he 1 (by norm_num)
      exact ⟨he, 1, Or.inl rfl, ⟨((F 1).ofBijective
        ((Representation.IsIrreducible.bijective_or_eq_zero (F 1)).resolve_right hn)).symm⟩⟩
    · let : Representation.IsIrreducible (L (-1)).toRepresentation :=
        evenSignedSubsetEigenspace_irreducible k he (-1) (by norm_num)
      exact ⟨he, -1, Or.inr rfl, ⟨((F (-1)).ofBijective
        ((Representation.IsIrreducible.bijective_or_eq_zero (F (-1))).resolve_right hn)).symm⟩⟩
  · left
    let : Representation.IsIrreducible ((signedSubsetRepresentation (ι := I) k).comp (Subgroup.subtype H)) :=
      signedSubsetRepresentation_even_irreducible k hk (by omega)
    exact ⟨he, ⟨(f.ofBijective
      ((Representation.IsIrreducible.bijective_or_eq_zero f).resolve_right hf)).symm⟩⟩

/-- The even signed permutation case of the classification, in the
coordinate realization and with the sign condition on unsigned triples.

Blueprint: unitary_shimura.petite_even_signed_permutation_group
-/
theorem evenSignedPermutation_trivial_or_twoRow_or_subset_of_card
    (ρ : Representation ℂ H V) [Representation.IsIrreducible ρ]
    (e : Fin 3 ↪ I) (h : ExcludesTripleSign (ρ.comp (evenSignedUnsigned (I := I)))) :
    Nonempty (ρ.Equiv (Representation.trivial ℂ H ℂ)) ∨
      (∃ j, 2 * (j + 1) ≤ Fintype.card I ∧ Nonempty (Representation.Equiv ρ
        ((twoRowDeletionKernel (ι := I) j).toRepresentation.comp
          (SemidirectProduct.rightHom.comp (Subgroup.subtype H))))) ∨
      ∃ k, k ≤ Fintype.card I ∧
        ((2 * k ≠ Fintype.card I ∧ Nonempty
          (Representation.Equiv ρ ((signedSubsetRepresentation (ι := I) k).comp (Subgroup.subtype H)))) ∨
         ∃ (hk : 2 * k = Fintype.card I) (s : ℂ), (s = 1 ∨ s = -1) ∧
           Nonempty (ρ.Equiv (evenSignedSubsetEigenspace (ι := I) k hk s).toRepresentation)) := by
  let : Nonempty I := ⟨e 0⟩
  obtain ⟨L, hL, f, hf₀, hf⟩ := coind_has_simple_quotient_on_restriction ρ
  let : Representation.IsIrreducible (k := ℂ) (V := L.toSubmodule) L.toRepresentation := hL
  have hcard : 3 ≤ Fintype.card I := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective e e.injective
  obtain ⟨t, ht, ht₁, ht₂⟩ := exists_odd_sign_commuting_triple (e 0) (e 1) (e 2) hcard
  have hc := coind_excludesTripleSign ρ h
    (show e 0 ≠ e 1 from fun he ↦ (by decide : _ ≠ _) (e.injective he))
    (show e 0 ≠ e 2 from fun he ↦ (by decide : _ ≠ _) (e.injective he))
    (show e 1 ≠ e 2 from fun he ↦ (by decide : _ ≠ _) (e.injective he))
    t ht ht₁ ht₂
  have hσ : ExcludesTripleSign (ι := I) (V := L.toSubmodule) (L.toRepresentation.comp U) := by
    intro a b c hab hac hbc v hv hw
    apply Subtype.ext
    exact hc hab hac hbc (congrArg Subtype.val hv) (congrArg Subtype.val hw)
  rcases signedPermutation_constant_weight_or_subset (V := L.toSubmodule) L.toRepresentation hσ with
    ⟨S, hS, hdiag⟩ | ⟨k, _, hk, ⟨E⟩⟩
  · have he := evenSigned_inflate ρ (fun ε he v ↦ by
      obtain ⟨w, rfl⟩ := hf v
      rw [← f.isIntertwining]
      change f (L.toRepresentation (D ε) w) = f w
      rw [hdiag]
      have hχ : subsetSign ε S = 1 := by
        rcases hS with rfl | rfl
        · simp [subsetSign]
        · exact he
      rw [hχ, one_smul])
    let q := SemidirectProduct.rightHom.comp (Subgroup.subtype H)
    have hq : Function.Surjective q := fun p ↦ ⟨evenSignedUnsigned p, rfl⟩
    let : Representation.IsIrreducible (ρ.comp (evenSignedUnsigned (I := I))) := by
      apply (irreducible_comp_surjective_iff q hq _).mp
      rw [← he]
      infer_instance
    rcases h.trivial_or_twoRow with htriv | ⟨j, hj, ⟨E⟩⟩
    · obtain ⟨E⟩ := htriv
      exact Or.inl ⟨Representation.Equiv.mk E.toLinearEquiv (fun g ↦ by
        rw [show ρ g = ρ (evenSignedUnsigned (q g)) from DFunLike.congr_fun he g]
        exact E.isIntertwining' (q g))⟩
    · exact Or.inr (Or.inl ⟨j, hj, ⟨Representation.Equiv.mk E.toLinearEquiv (fun g ↦ by
        rw [show ρ g = ρ (evenSignedUnsigned (q g)) from DFunLike.congr_fun he g]
        exact E.isIntertwining' (q g))⟩⟩)
  · let F : Representation.IntertwiningMap
        ((signedSubsetRepresentation (ι := I) k).comp (Subgroup.subtype H)) ρ :=
      { toLinearMap := f.toLinearMap.comp E.symm.toLinearEquiv.toLinearMap
        isIntertwining' := fun g ↦ LinearMap.ext fun v ↦ by
          change f (E.symm.toLinearEquiv (signedSubsetRepresentation k (g : G) v)) =
            ρ g (f (E.symm.toLinearEquiv v))
          rw [← f.isIntertwining]
          exact congrArg f (DFunLike.congr_fun (E.symm.isIntertwining' (g : G)) v) }
    have hF : F ≠ 0 := by
      intro hz
      have hf₀' : f = 0 := by
        ext v
        have hv := DFunLike.congr_fun hz (E.toLinearEquiv v)
        change f (E.symm.toLinearEquiv (E.toLinearEquiv v)) = 0 at hv
        simpa using hv
      exact hf₀ hf₀'
    exact Or.inr (Or.inr ⟨k, hk.le, evenSigned_quotient_of_subset ρ hk.le F hF⟩)

/-- The three alternatives for the even signed permutation group in rank at least four.

Blueprint: unitary_shimura.petite_even_signed_permutation_group
-/
theorem evenSignedPermutation_trivial_or_twoRow_or_subset
    (ρ : Representation ℂ H V) [Representation.IsIrreducible ρ]
    (e : Fin 4 ↪ I) (h : ExcludesTripleSign (ρ.comp (evenSignedUnsigned (I := I)))) :
    Nonempty (ρ.Equiv (Representation.trivial ℂ H ℂ)) ∨
      (∃ j, 2 * (j + 1) ≤ Fintype.card I ∧ Nonempty (Representation.Equiv ρ
        ((twoRowDeletionKernel (ι := I) j).toRepresentation.comp
          (SemidirectProduct.rightHom.comp (Subgroup.subtype H))))) ∨
      ∃ k, k ≤ Fintype.card I ∧
        ((2 * k ≠ Fintype.card I ∧ Nonempty
          (Representation.Equiv ρ ((signedSubsetRepresentation (ι := I) k).comp (Subgroup.subtype H)))) ∨
         ∃ (hk : 2 * k = Fintype.card I) (s : ℂ), (s = 1 ∨ s = -1) ∧
           Nonempty (ρ.Equiv (evenSignedSubsetEigenspace (ι := I) k hk s).toRepresentation)) :=
  evenSignedPermutation_trivial_or_twoRow_or_subset_of_card ρ ((Fin.castSuccEmb : Fin 3 ↪ Fin 4).trans e) h



section RootPairing

open RootPairing

variable {ι M N : Type*}
  [Fintype ι] [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
  [AddCommGroup N] [Module ℝ N]
  {P : RootPairing ι ℝ M N} [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]

/-- The classification in an even signed permutation realization identifying
an adjacent simple-root pair with a pair of unsigned coordinate transpositions.

Blueprint: unitary_shimura.petite_even_signed_permutation_group
-/
theorem petiteWeylRepresentation_evenSigned_trivial_or_twoRow_or_subset
    {b : P.Base} {ρ : Representation ℂ P.weylGroup V}
    [Representation.IsIrreducible ρ] (hρ : IsPetiteWeylRepresentation P b ρ)
    (q : H ≃* P.weylGroup) (e : Fin 4 ↪ I)
    (ht : ∃ (a b' c : I) (i j : ι),
      a ≠ b' ∧ a ≠ c ∧ b' ≠ c ∧ i ∈ b.support ∧ j ∈ b.support ∧ AreAdjacentRoots P i j ∧
      q (evenSignedUnsigned (swap a b')) = weylGroup.ofIdx P i ∧
      q (evenSignedUnsigned (swap a c)) = weylGroup.ofIdx P j) :
    let R := ρ.comp q.toMonoidHom
    Nonempty (Representation.Equiv R (Representation.trivial ℂ H ℂ)) ∨
      (∃ j, 2 * (j + 1) ≤ Fintype.card I ∧ Nonempty (Representation.Equiv R
        ((twoRowDeletionKernel (ι := I) j).toRepresentation.comp
          (SemidirectProduct.rightHom.comp (Subgroup.subtype H))))) ∨
      ∃ k, k ≤ Fintype.card I ∧
        ((2 * k ≠ Fintype.card I ∧ Nonempty (Representation.Equiv R
          ((signedSubsetRepresentation (ι := I) k).comp (Subgroup.subtype H)))) ∨
         ∃ (hk : 2 * k = Fintype.card I) (s : ℂ), (s = 1 ∨ s = -1) ∧
           Nonempty (Representation.Equiv R
             (evenSignedSubsetEigenspace (ι := I) k hk s).toRepresentation)) := by
  dsimp only
  let R := ρ.comp q.toMonoidHom
  let : Representation.IsIrreducible R :=
    (irreducible_comp_surjective_iff q.toMonoidHom q.surjective ρ).mpr inferInstance
  apply evenSignedPermutation_trivial_or_twoRow_or_subset R e
  obtain ⟨a, b', c, i, j, hab, hac, hbc, hi, hj, ha, hqi, hqj⟩ := ht
  apply excludesTripleSign_of_single_triple _ hab hac hbc
  intro v hv hw
  by_contra hne
  apply IsPetiteWeylRepresentation.simple_pair P hρ hi hj ha
  apply (containsRootPairSign_iff_exists_eigenvector P ρ i j).mpr
  exact ⟨v, hne, by simpa only [R, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hqi] using hv,
    by simpa only [R, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hqj] using hw⟩

end RootPairing


end Langlands.RealCoveringGroups
