import LanglandsLean.AlgebraicGroups.RootData.CoordinateRootDatumBaseChange
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.C.Datum
import TauCeti.LinearAlgebra.RootSystem.HomInvariance
import Mathlib.Data.ZMod.Basic

/-!
# Short-root transport in the integral type C root datum

The home node is `root_data.type_c_short_root_transport`.
-/

noncomputable section

open Matrix TauCeti.DynkinType TauCeti.DynkinType.TypeC
open scoped BigOperators Classical

namespace Langlands.RootData

variable {n : ℕ}

private abbrev cDatum (n : ℕ) := typeCSimplyConnectedRootDatum n

private abbrev cIndex (i : TypeCIndex n) : Fin (2 * n ^ 2) :=
  typeCIndexEquiv n i

/-- The parity of a root pairing in the type C datum depends only on the
two coordinates of the root and on the coordinates of its coroot partner.
A diagonal coroot contributes its coordinate once.

Blueprint: root_data.type_c_short_root_transport
-/
theorem typeC_pairing_mod_two (a b c d : Fin n) (s t : Bool) :
    ((cDatum n).pairing (cIndex (a, b, s)) (cIndex (c, d, t)) : ZMod 2) =
      (if a = c then 1 else 0) + (if b = c then 1 else 0) +
        (if c = d then 0 else (if a = d then 1 else 0) + (if b = d then 1 else 0)) := by
  change (((cDatum n).root (cIndex (a, b, s)) ⬝ᵥ
    (cDatum n).coroot (cIndex (c, d, t)) : ℤ) : ZMod 2) = _
  have hweight (i j : Fin n) : weight n (i : ℕ) ⬝ᵥ coweight n (j : ℕ) =
      if i = j then 1 else 0 := by
    rw [weight_dotProduct_coweight i.isLt]
    simp only [Fin.val_inj]
  have hneg : ∀ x : ZMod 2, -x = x := by decide
  have hsub (x y : ZMod 2) : x - y = x + y := by rw [sub_eq_add_neg, hneg]
  rcases lt_trichotomy c d with hcd | rfl | hdc
  · rw [coroot_typeCIndexEquiv_of_lt hcd, if_neg hcd.ne]
    by_cases hab : a < b
    · rw [root_typeCIndexEquiv_of_lt hab]
      cases s <;> cases t <;>
        simp [sub_dotProduct, dotProduct_sub, neg_dotProduct, dotProduct_neg,
          hweight, hneg, hsub, add_assoc, add_left_comm, add_comm]
    · rw [root_typeCIndexEquiv_of_not_lt hab]
      cases s <;> cases t <;>
        simp [add_dotProduct, dotProduct_sub, neg_dotProduct, dotProduct_neg,
          hweight, hneg, hsub, add_assoc, add_left_comm, add_comm]
  · rw [coroot_typeCIndexEquiv_diag, if_pos rfl]
    by_cases hab : a < b
    · rw [root_typeCIndexEquiv_of_lt hab]
      cases s <;> cases t <;>
        simp [sub_dotProduct, neg_dotProduct, dotProduct_neg, hweight, hneg, hsub, add_comm]
    · rw [root_typeCIndexEquiv_of_not_lt hab]
      cases s <;> cases t <;>
        simp [add_dotProduct, neg_dotProduct, dotProduct_neg, hweight, hneg, add_comm]
  · rw [coroot_typeCIndexEquiv_of_gt hdc, if_neg hdc.ne']
    by_cases hab : a < b
    · rw [root_typeCIndexEquiv_of_lt hab]
      cases s <;> cases t <;>
        simp [sub_dotProduct, dotProduct_add, neg_dotProduct, dotProduct_neg,
          hweight, hneg, hsub, add_assoc, add_left_comm, add_comm]
    · rw [root_typeCIndexEquiv_of_not_lt hab]
      cases s <;> cases t <;>
        simp [add_dotProduct, dotProduct_add, neg_dotProduct, dotProduct_neg,
          hweight, hneg, add_assoc, add_left_comm, add_comm]

/-- In the type C root datum, the two signs indexed by the pairs
$\{p,a\}$ and $\{p,b\}$ sum to the sign indexed by $\{a,b\}$.

Blueprint: root_data.type_c_short_root_transport
-/
theorem typeC_pairing_mod_two_add
    (p a b c d : Fin n) (s t : Bool) :
    ((cDatum n).pairing (cIndex (a, b, s)) (cIndex (c, d, t)) : ZMod 2) =
      ((cDatum n).pairing (cIndex (p, a, false)) (cIndex (c, d, t)) : ZMod 2) +
      ((cDatum n).pairing (cIndex (p, b, false)) (cIndex (c, d, t)) : ZMod 2) := by
  simp only [typeC_pairing_mod_two]
  have hadd : ∀ x : ZMod 2, x + x = 0 := by decide
  by_cases hcd : c = d
  · simp only [if_pos hcd, add_zero]
    symm
    calc
      _ = ((if p = c then (1 : ZMod 2) else 0) + (if p = c then 1 else 0)) +
          ((if a = c then 1 else 0) + (if b = c then 1 else 0)) := by ac_rfl
      _ = _ := by rw [hadd, zero_add]
  · simp only [if_neg hcd]
    symm
    calc
      _ = ((if p = c then (1 : ZMod 2) else 0) + (if p = c then 1 else 0)) +
          ((if p = d then 1 else 0) + (if p = d then 1 else 0)) +
          (((if a = c then 1 else 0) + (if b = c then 1 else 0)) +
            ((if a = d then 1 else 0) + (if b = d then 1 else 0))) := by ac_rfl
      _ = _ := by rw [hadd, hadd, zero_add, zero_add]
/-- The signs of the short roots $e_0-e_i$ on their own coroots
have zero diagonal and one in every other entry modulo two.

Blueprint: root_data.type_c_short_root_transport
-/
theorem typeC_star_pairing_mod_two (i j : Fin n) :
    ((cDatum (n + 1)).pairing (cIndex (0, j.succ, false))
      (cIndex (0, i.succ, false)) : ZMod 2) = if j = i then 0 else 1 := by
  rw [typeC_pairing_mod_two]
  have hi : (0 : Fin (n + 1)) ≠ i.succ := Fin.ne_of_lt (Fin.succ_pos i)
  have hj : j.succ ≠ (0 : Fin (n + 1)) := (Fin.ne_of_lt (Fin.succ_pos j)).symm
  by_cases h : j = i
  · subst j
    simp [hi, Ne.symm hi, show (1 : ZMod 2) + 1 = 0 by decide]
  · have h' : j.succ ≠ i.succ := fun h₀ ↦ h (Fin.succ_injective _ h₀)
    simp [h, h', hi, hj]

/-- Every long root pairs evenly with every coroot.

Blueprint: root_data.type_c_short_root_transport
-/
theorem typeC_long_pairing_mod_two (a c d : Fin n) (s t : Bool) :
    ((cDatum n).pairing (cIndex (a, a, s)) (cIndex (c, d, t)) : ZMod 2) = 0 := by
  simp only [typeC_pairing_mod_two]
  have hadd : ∀ x : ZMod 2, x + x = 0 := by decide
  simp [hadd]

private abbrev cRoot (i : TypeCIndex n) := (cDatum n).root (cIndex i)
private abbrev cCoroot (i : TypeCIndex n) := (cDatum n).coroot (cIndex i)

/-- The pairing of root $i$ with coroot $j$ in the pinned type C datum.

Blueprint: root_data.type_c_short_root_transport
-/
abbrev typeCPair (i j : TypeCIndex n) : ℤ := (cDatum n).pairing (cIndex i) (cIndex j)

/-- Root indices in the standard type C datum are preserved under the
corresponding linear reflections on the character lattice.

Blueprint: root_data.type_c_short_root_transport
-/
def typeCReflection (i j : TypeCIndex n) : TypeCIndex n :=
  (typeCIndexEquiv n).symm ((cDatum n).reflectionPerm (cIndex i) (cIndex j))

private theorem typeC_root_reflection (i j : TypeCIndex n) :
    cRoot (typeCReflection i j) = cRoot j - typeCPair j i • cRoot i := by
  unfold cRoot typeCPair cIndex cDatum typeCReflection
  rw [Equiv.apply_symm_apply, RootPairing.root_reflectionPerm, RootPairing.reflection_apply_root]

private theorem weight_coweight_pairing (i j : Fin n) :
    weight n (i : ℕ) ⬝ᵥ coweight n (j : ℕ) = if i = j then 1 else 0 := by
  rw [weight_dotProduct_coweight i.isLt]
  simp only [Fin.val_inj]

/-- Reflection in the long root $2e_a$ changes $e_a-e_b$ into $-e_a-e_b$.
Reflection in $2e_b$ changes $e_a-e_b$ into $e_a+e_b$.

Blueprint: root_data.type_c_short_root_transport
-/
theorem typeC_reflect_long_on_difference {a b : Fin n} (hab : a < b) (s : Bool) :
    typeCReflection (a, a, false) (a, b, s) = (b, a, !s) ∧
    typeCReflection (b, b, false) (a, b, s) = (b, a, s) := by
  have h : ¬ b < a := not_lt.mpr hab.le
  have hn : a ≠ b := hab.ne
  constructor <;>
    apply (typeCIndexEquiv n).injective <;>
    apply (cDatum n).root.injective <;>
    change cRoot (typeCReflection _ _) = cRoot _ <;>
    rw [typeC_root_reflection] <;>
    change cRoot _ - (cRoot _ ⬝ᵥ cCoroot _) • cRoot _ = cRoot _ <;>
    unfold cRoot cCoroot cIndex cDatum <;>
    rw [root_typeCIndexEquiv_of_lt hab, coroot_typeCIndexEquiv_diag,
      root_typeCIndexEquiv_of_not_lt (lt_irrefl _), root_typeCIndexEquiv_of_not_lt h] <;>
    cases s <;>
    simp [sub_dotProduct, neg_dotProduct, weight_coweight_pairing, hn, Ne.symm hn] <;>
    abel

/-- For $a<b$ distinct from $0$, reflection in $e_0-e_a$ carries
$e_0-e_b$ to $e_a-e_b$. The pairing used in endpoint conjugation is one.

Blueprint: root_data.type_c_short_root_transport
-/
theorem typeC_reflect_between_star_roots {a b : Fin (n+1)}
    (ha : 0 < a) (hab : a < b) :
    typeCReflection (0, a, false) (0, b, false) = (a, b, false) ∧
    typeCPair (0, a, false) (0, b, false) = 1 := by
  have hb : 0 < b := ha.trans hab
  have hs (u v : Fin (n+1)) (hu : 0 < u) (hv : 0 < v) (hne : u ≠ v) :
      typeCPair (0, u, false) (0, v, false) = 1 := by
    change cRoot (0, u, false) ⬝ᵥ cCoroot (0, v, false) = 1
    unfold cRoot cCoroot cIndex cDatum
    rw [root_typeCIndexEquiv_of_lt hu, coroot_typeCIndexEquiv_of_lt hv]
    simp only [signedWeight_false, signedCoweight_false, sub_dotProduct, dotProduct_sub]
    rw [weight_coweight_pairing (0 : Fin (n + 1)) 0, weight_coweight_pairing u 0,
      weight_coweight_pairing 0 v, weight_coweight_pairing u v]
    simp [hne, hu.ne', hv.ne]
  refine ⟨?_, hs a b ha hb hab.ne⟩
  apply (typeCIndexEquiv (n+1)).injective
  apply (cDatum (n+1)).root.injective
  change cRoot (typeCReflection (0, a, false) (0, b, false)) = cRoot (a, b, false)
  rw [typeC_root_reflection, hs b a hb ha hab.ne.symm, one_smul]
  unfold cRoot cIndex cDatum
  rw [root_typeCIndexEquiv_of_lt ha, root_typeCIndexEquiv_of_lt hb,
    root_typeCIndexEquiv_of_lt hab]
  simp only [signedWeight_false]
  abel

/-- A function on the short roots invariant under long reflections is
determined by its values on the differences $e_a-e_b$ for $a<b$.

Blueprint: root_data.type_c_short_root_transport
-/
theorem typeC_shortRoot_value_eq_difference {H : Type*}
    (m : TypeCIndex n → H)
    (hinv : ∀ (a b c : Fin n) (s : Bool), b ≠ c →
      m (typeCReflection (a, a, false) (b, c, s)) = m (b, c, s))
    (a b : Fin n) (s : Bool) (hab : a ≠ b) :
    ∃ i j : Fin n, i < j ∧ m (a, b, s) = m (i, j, false) := by
  have hsign {i j : Fin n} (hij : i < j) : m (i, j, true) = m (i, j, false) := by
    have ha := (typeC_reflect_long_on_difference hij false).1
    have hb := (typeC_reflect_long_on_difference hij true).2
    exact ((hinv j i j true hij.ne).symm.trans (congrArg m hb)).trans
      ((congrArg m ha).symm.trans (hinv i i j false hij.ne))
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · refine ⟨a, b, hlt, ?_⟩
    cases s
    · rfl
    · exact hsign hlt
  · refine ⟨b, a, hgt, ?_⟩
    have h := ((congrArg m (typeC_reflect_long_on_difference hgt s).2).symm).trans
      (hinv a b a s hgt.ne)
    exact h.trans (by cases s; exact rfl; exact hsign hgt)


private theorem typeC_long_root_length_twice
    (ℓ : TypeCIndex n → ℤ)
    (hℓ : ∀ i j, typeCPair j i * ℓ i = typeCPair i j * ℓ j)
    {a b : Fin n} (hab : a ≠ b) (s : Bool) :
    ℓ (a, a, false) = 2 * ℓ (a, b, s) ∧
    ℓ (b, b, false) = 2 * ℓ (a, b, s) := by
  have hn : b ≠ a := hab.symm
  have ha := hℓ (a, a, false) (a, b, s)
  have hb := hℓ (b, b, false) (a, b, s)
  change (cRoot (a, b, s) ⬝ᵥ cCoroot (a, a, false)) * ℓ (a, a, false) =
    (cRoot (a, a, false) ⬝ᵥ cCoroot (a, b, s)) * ℓ (a, b, s) at ha
  change (cRoot (a, b, s) ⬝ᵥ cCoroot (b, b, false)) * ℓ (b, b, false) =
    (cRoot (b, b, false) ⬝ᵥ cCoroot (a, b, s)) * ℓ (a, b, s) at hb
  unfold cRoot cCoroot cIndex cDatum at ha hb
  rw [coroot_typeCIndexEquiv_diag, root_typeCIndexEquiv_of_not_lt (lt_irrefl a)] at ha
  rw [coroot_typeCIndexEquiv_diag, root_typeCIndexEquiv_of_not_lt (lt_irrefl b)] at hb
  rcases lt_or_gt_of_ne hab with h | h
  · rw [root_typeCIndexEquiv_of_lt h, coroot_typeCIndexEquiv_of_lt h] at ha hb
    cases s <;>
      simp [sub_dotProduct, add_dotProduct, dotProduct_sub, dotProduct_neg, neg_dotProduct,
        weight_coweight_pairing, hab, hn] at ha hb <;>
      constructor <;> omega
  · rw [root_typeCIndexEquiv_of_not_lt (not_lt.mpr h.le), coroot_typeCIndexEquiv_of_gt h] at ha hb
    cases s <;>
      simp [add_dotProduct, dotProduct_add, dotProduct_neg, neg_dotProduct,
        weight_coweight_pairing, hab, hn] at ha hb <;>
      constructor <;> omega

/-- In the type C datum the nondiagonal indices are the roots whose
length is strictly smaller than the maximal root length.

Blueprint: root_data.type_c_short_root_transport
-/
theorem typeC_shortRoot_iff_not_maximal_length
    (ℓ : TypeCIndex n → ℤ) (hpos : ∀ i, 0 < ℓ i)
    (hℓ : ∀ i j, typeCPair j i * ℓ i = typeCPair i j * ℓ j)
    (a b : Fin n) (s : Bool) :
    a ≠ b ↔ ¬ ∀ j, ℓ j ≤ ℓ (a, b, s) := by
  have hlong (a b : Fin n) : ℓ (a, a, false) = ℓ (b, b, false) := by
    by_cases h : a = b
    · subst b
      rfl
    · obtain ⟨ha, hb⟩ := typeC_long_root_length_twice ℓ hℓ h false
      exact ha.trans hb.symm
  have hneg (a : Fin n) (s : Bool) : ℓ (a, a, s) = ℓ (a, a, false) := by
    cases s
    · rfl
    · have h := hℓ (a, a, true) (a, a, false)
      change (cRoot (a, a, false) ⬝ᵥ cCoroot (a, a, true)) * ℓ (a, a, true) =
        (cRoot (a, a, true) ⬝ᵥ cCoroot (a, a, false)) * ℓ (a, a, false) at h
      unfold cRoot cCoroot cIndex cDatum at h
      simp only [root_typeCIndexEquiv_of_not_lt (lt_irrefl a), coroot_typeCIndexEquiv_diag,
        signedWeight_false, signedWeight_true, signedCoweight_false, signedCoweight_true,
        add_dotProduct, dotProduct_neg, neg_dotProduct] at h
      have hv : weight n (a : ℕ) ⬝ᵥ coweight n (a : ℕ) = 1 :=
        (weight_coweight_pairing a a).trans (if_pos rfl)
      rw [hv] at h
      norm_num at h
      omega
  constructor
  · intro h hmax
    have he := (typeC_long_root_length_twice ℓ hℓ h s).1
    have hle := hmax (a, a, false)
    have hp := hpos (a, b, s)
    omega
  · contrapose!
    intro h
    subst b
    rintro ⟨c, d, t⟩
    rw [hneg a s, hlong a c]
    by_cases hcd : c = d
    · subst d
      exact (hneg c t).le
    · have he := (typeC_long_root_length_twice ℓ hℓ hcd t).1
      have hp := hpos (c, d, t)
      omega

/-- A split Cartan of type C has the classical root indexing, with its
Cartan integers and Weyl reflections.

Blueprint: root_data.type_c_short_root_transport
-/
theorem exists_typeC_indexing_of_hasCartanType
    {I X Y : Type*} [Finite I] [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (P : RootPairing I ℝ X Y)
    [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    (b : P.Base) (hC : TauCeti.HasCartanType P b (.C n)) :
    ∃ e : I ≃ TypeCIndex n,
      (∀ i j, P.pairingIn ℤ i j = typeCPair (e i) (e j)) ∧
      ∀ i j, e (P.reflectionPerm i j) = typeCReflection (e i) (e j) := by
  let Q := cDatum n
  let hQ := toLinearMap_typeCSimplyConnectedRootDatum (n := n)
  let Q' := TauCeti.rootPairingBaseChange ℝ Q hQ
  obtain ⟨E⟩ := nonempty_equiv_coordinateBaseChange_of_hasCartanType ℝ Q hQ
    (typeCSimplyConnectedBase n) P b (.C n) hC
    (hasCartanType_typeCSimplyConnectedRootDatum n) (by simp [rank])
    (abs_pairing_typeCSimplyConnectedRootDatum_le_two)
  let e := E.indexEquiv.trans (typeCIndexEquiv n).symm
  have he (i : I) : cIndex (e i) = E.indexEquiv i := (typeCIndexEquiv n).apply_symm_apply _
  refine ⟨e, ?_, ?_⟩
  · intro i j
    have hp := (E.toHom.pairingIn_indexEquiv ℤ i j).symm
    change P.pairingIn ℤ i j = Q'.pairingIn ℤ (E.indexEquiv i) (E.indexEquiv j) at hp
    rw [hp, TauCeti.pairingIn_rootPairingBaseChange]
    change _ = Q.pairing (cIndex (e i)) (cIndex (e j))
    rw [he, he]
    simpa using Q.algebraMap_pairingIn ℤ (E.indexEquiv i) (E.indexEquiv j)
  · intro i j
    have hr := E.toHom.indexEquiv_reflectionPerm i j
    change E.indexEquiv (P.reflectionPerm i j) =
      Q'.reflectionPerm (E.indexEquiv i) (E.indexEquiv j) at hr
    rw [TauCeti.reflectionPerm_rootPairingBaseChange] at hr
    unfold typeCReflection
    rw [he, he]
    exact congrArg (typeCIndexEquiv n).symm hr


end Langlands.RootData
