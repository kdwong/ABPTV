import LanglandsLean.AlgebraicGroups.RootData.CoordinateRootDatumBaseChange
import TauCeti.LinearAlgebra.RootSystem.HomInvariance
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.F4.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Data.ZMod.Basic

/-!
# Short-root transport in the integral F₄ root datum

The home node is `root_data.f4_short_root_transport`.
-/

open TauCeti.DynkinType Matrix
open scoped BigOperators

namespace Langlands.RootData

/-- In the simply connected F₄ datum, the short roots have even coefficients
on the first two simple coroots in their coroot coordinates.

Blueprint: root_data.f4_short_root_transport
-/
abbrev f4ShortRoot (i : Fin 48) : Prop :=
  f4Coroot i 0 % 2 = 0 ∧ f4Coroot i 1 % 2 = 0

private abbrev f4LongReflectionGenerators : List (Fin 48) := [0, 1, 7, 9]

private def f4ShortOrbit (s : Finset (Fin 48)) : Finset (Fin 48) :=
  s ∪ (f4LongReflectionGenerators.toFinset.biUnion fun i ↦ s.image (f4ReflectionIndex i))

private theorem f4LongReflectionGenerators_are_long :
    ∀ i ∈ f4LongReflectionGenerators, ¬ f4ShortRoot i := by
  decide +revert

private theorem f4ShortRoot_long_reflection (i j : Fin 48) :
    i ∈ f4LongReflectionGenerators → f4ShortRoot j → f4ShortRoot (f4ReflectionIndex i j) := by
  decide +revert

set_option maxRecDepth 8192 in
private theorem f4ShortRoot_orbits :
    ∀ i : Fin 48, f4ShortRoot i →
      i ∈ f4ShortOrbit (f4ShortOrbit (f4ShortOrbit ({2, 3, 4} : Finset (Fin 48)))) := by
  decide +revert

/-- A function on the short roots that is invariant under all long-root
reflections takes only its values at the three displayed representatives.

Blueprint: root_data.f4_short_root_transport
-/
theorem f4_shortRoot_value_eq_representative
    {A : Type*} (m : Fin 48 → A)
    (hm : ∀ i j : Fin 48, ¬ f4ShortRoot i → f4ShortRoot j →
      m (f4ReflectionIndex i j) = m j)
    (i : Fin 48) (hi : f4ShortRoot i) :
    m i = m 2 ∨ m i = m 3 ∨ m i = m 4 := by
  let P (j : Fin 48) := f4ShortRoot j ∧ (m j = m 2 ∨ m j = m 3 ∨ m j = m 4)
  have hstep (s : Finset (Fin 48)) (hs : ∀ j ∈ s, P j) :
      ∀ j ∈ f4ShortOrbit s, P j := by
    intro j hj
    simp only [f4ShortOrbit, Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset,
      Finset.mem_image] at hj
    rcases hj with hj | ⟨k, hk, l, hl, rfl⟩
    · exact hs j hj
    · obtain ⟨hlshort, hlvalue⟩ := hs l hl
      refine ⟨f4ShortRoot_long_reflection k l hk hlshort, ?_⟩
      rw [hm k l (f4LongReflectionGenerators_are_long k hk) hlshort]
      exact hlvalue
  have hstart : ∀ j ∈ ({2, 3, 4} : Finset (Fin 48)), P j := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · exact ⟨by decide, Or.inl rfl⟩
    · exact ⟨by decide, Or.inr (Or.inl rfl)⟩
    · exact ⟨by decide, Or.inr (Or.inr rfl)⟩
  exact (hstep _ (hstep _ (hstep _ hstart)) i (f4ShortRoot_orbits i hi)).2

private abbrev f4LengthScale (i : Fin 48) : ℤ := if f4ShortRoot i then 1 else 2

set_option maxRecDepth 8192 in
private theorem f4LengthScale_pairing (i j : Fin 48) :
    (f4Root j ⬝ᵥ f4Coroot i) * f4LengthScale i =
      (f4Root i ⬝ᵥ f4Coroot j) * f4LengthScale j := by
  decide +revert

set_option maxRecDepth 8192 in
private theorem f4_nonorthogonal_pairing_chain (i : Fin 48) :
    ∃ j : Fin 48, f4Root j ⬝ᵥ f4Coroot 0 ≠ 0 ∧ f4Root i ⬝ᵥ f4Coroot j ≠ 0 := by
  decide +revert

/-- The short-root predicate in the pinned F₄ datum is exactly failure to
have maximal length, for any positive lengths satisfying the Cartan pairing
relations.

Blueprint: root_data.f4_short_root_transport
-/
theorem f4_shortRoot_iff_not_maximal_length (l : Fin 48 → ℤ) (hl : ∀ i, 0 < l i)
    (hpair : ∀ i j, (f4Root j ⬝ᵥ f4Coroot i) * l i =
      (f4Root i ⬝ᵥ f4Coroot j) * l j) (i : Fin 48) :
    f4ShortRoot i ↔ ¬ ∀ j, l j ≤ l i := by
  have hscale (j : Fin 48) : 0 < f4LengthScale j := by
    change 0 < (if f4ShortRoot j then (1 : ℤ) else 2)
    split <;> decide
  have hrel (j k : Fin 48) (h : f4Root k ⬝ᵥ f4Coroot j ≠ 0) :
      l j * f4LengthScale k = l k * f4LengthScale j := by
    apply mul_left_cancel₀ h
    calc
      (f4Root k ⬝ᵥ f4Coroot j) * (l j * f4LengthScale k) =
          ((f4Root k ⬝ᵥ f4Coroot j) * l j) * f4LengthScale k := (mul_assoc _ _ _).symm
      _ = ((f4Root j ⬝ᵥ f4Coroot k) * l k) * f4LengthScale k := by rw [hpair j k]
      _ = l k * ((f4Root j ⬝ᵥ f4Coroot k) * f4LengthScale k) := by ring
      _ = l k * ((f4Root k ⬝ᵥ f4Coroot j) * f4LengthScale j) := by
        rw [f4LengthScale_pairing k j]
      _ = (f4Root k ⬝ᵥ f4Coroot j) * (l k * f4LengthScale j) := by ring
  have hlength (j : Fin 48) : l j * 2 = l 0 * f4LengthScale j := by
    obtain ⟨k, hk, hj⟩ := f4_nonorthogonal_pairing_chain j
    have h₁ := hrel 0 k hk
    have h₂ := hrel k j hj
    have h0 : f4LengthScale 0 = 2 := by decide
    rw [h0] at h₁
    apply mul_right_cancel₀ (ne_of_gt (hscale k))
    calc
      l j * 2 * f4LengthScale k = (l j * f4LengthScale k) * 2 := by ring
      _ = (l k * f4LengthScale j) * 2 := by rw [← h₂]
      _ = (l k * 2) * f4LengthScale j := by ring
      _ = (l 0 * f4LengthScale k) * f4LengthScale j := by rw [← h₁]
      _ = l 0 * f4LengthScale j * f4LengthScale k := by ring
  constructor
  · intro hi hmax
    have he : l i * 2 = l 0 := by simpa only [f4LengthScale, if_pos hi, mul_one] using hlength i
    have hle := hmax 0
    have hpos := hl i
    omega
  · intro hmax
    by_contra hi
    apply hmax
    intro j
    have he : l i * 2 = l 0 * 2 := by simpa only [f4LengthScale, if_neg hi] using hlength i
    have hpos := hl j
    by_cases hj : f4ShortRoot j
    · have he' : l j * 2 = l 0 := by simpa only [f4LengthScale, if_pos hj, mul_one] using hlength j
      omega
    · have he' : l j * 2 = l 0 * 2 := by simpa only [f4LengthScale, if_neg hj] using hlength j
      omega


set_option maxRecDepth 8192 in
/-- In the simple-coroot coordinates modulo two, the long-root pairings
vanish exactly on the plane spanned by the two short simple coroots.

Blueprint: root_data.f4_short_root_transport
-/
theorem f4_longRoot_pairings_mod_two_iff (x : Fin 4 → ZMod 2) :
    (∀ i : Fin 48, ¬ f4ShortRoot i → ∑ j, (f4Root i j : ZMod 2) * x j = 0) ↔
      x 0 = 0 ∧ x 1 = 0 := by
  decide +revert

set_option maxRecDepth 8192 in
/-- The simultaneous kernel of all root pairings in the simple-coroot
coordinates modulo two is trivial.

Blueprint: root_data.f4_short_root_transport
-/
theorem f4_root_pairings_mod_two_iff (x : Fin 4 → ZMod 2) :
    (∀ i : Fin 48, ∑ j, (f4Root i j : ZMod 2) * x j = 0) ↔ x = 0 := by
  decide +revert

set_option maxRecDepth 8192 in
/-- Long-root reflection preserves the reduction modulo two of a short coroot.

Blueprint: root_data.f4_short_root_transport
-/
theorem f4_shortCoroot_mod_two_long_reflection (i j : Fin 48) :
    ¬ f4ShortRoot i → f4ShortRoot j →
      (fun k : Fin 4 ↦ (f4Coroot (f4ReflectionIndex i j) k : ZMod 2)) =
        fun k : Fin 4 ↦ (f4Coroot j k : ZMod 2) := by
  decide +revert

/-- Reflection in the second short simple root takes the first short simple
root to the third short-root orbit representative, with odd Cartan pairing.

Blueprint: root_data.f4_short_root_transport
-/
theorem f4_shortRoot_representative_reflection :
    f4ReflectionIndex 3 2 = 4 ∧ f4Root 3 ⬝ᵥ f4Coroot 2 = -1 := by
  decide


set_option maxHeartbeats 2000000 in
/-- The pinned type F₄ indices can be chosen compatibly with the given
simple roots, integral pairings, and root reflections.

Blueprint: root_data.f4_short_root_transport
-/
theorem exists_f4_indexing_of_hasCartanType
    {I X Y : Type*} [Finite I] [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (P : RootPairing I ℝ X Y)
    [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    (b : P.Base) (hF4 : TauCeti.HasCartanType P b .F4) :
    ∃ (e : I ≃ Fin 48) (e₀ : b.support ≃ Fin 4),
      (∀ i : b.support, e i.val = Fin.castAdd 44 (e₀ i)) ∧
      (∀ i j, P.pairingIn ℤ i j = f4Root (e i) ⬝ᵥ f4Coroot (e j)) ∧
      ∀ i j, e (P.reflectionPerm i j) = f4ReflectionIndex (e i) (e j) := by
  classical
  let Q := f4SimplyConnectedRootDatum
  let hQ := f4SimplyConnectedRootDatum_toLinearMap_apply_apply
  let Q' := TauCeti.rootPairingBaseChange ℝ Q hQ
  let b' := TauCeti.rootPairingBaseChangeBase ℝ Q hQ f4SimplyConnectedBase
  let : Q.IsReduced := isReduced_of_abs_pairing_le_two Q abs_pairing_f4SimplyConnectedRootDatum_le_two
  let : Q'.IsReduced := TauCeti.isReduced_rootPairingBaseChange ℝ Q hQ
  let : Q'.IsRootSystem := isRootSystem_coordinateBaseChange_of_card_support ℝ Q hQ
    f4SimplyConnectedBase
    (hasCartanType_f4SimplyConnectedRootDatum.card_support.trans (by simp [TauCeti.DynkinType.rank]))
  have htype : TauCeti.HasCartanType Q' b' .F4 :=
    hasCartanType_coordinateBaseChange ℝ Q hQ f4SimplyConnectedBase .F4
      hasCartanType_f4SimplyConnectedRootDatum
  obtain ⟨eₛ, heₛ⟩ := hF4.exists_supportEquiv_cartanMatrix_eq htype
  let E := b.equivOfCartanMatrixEq b' eₛ heₛ
  let j : Fin 4 ≃ f4SimplyConnectedBase.support := Equiv.ofBijective
    (fun i ↦ ⟨Fin.castAdd 44 i, by
      simp only [f4SimplyConnectedBase_support, f4Support, TauCeti.mem_simpleSupport]
      exact ⟨i, rfl⟩⟩)
    ⟨fun i j h ↦ Fin.castAdd_injective 4 44 (congrArg Subtype.val h), fun x ↦ by
      have hx : (x : Fin 48) ∈ f4Support := x.property
      obtain ⟨i, hi⟩ := (TauCeti.mem_simpleSupport (Fin.castAdd_injective 4 44)).mp hx
      exact ⟨i, Subtype.ext hi⟩⟩
  let s := TauCeti.supportEquivRootPairingBaseChangeBase ℝ Q hQ f4SimplyConnectedBase
  let e₀ := (eₛ.trans s).trans j.symm
  refine ⟨E.indexEquiv, e₀, ?_, ?_, ?_⟩
  · intro i
    rw [TauCeti.equivOfCartanMatrixEq_indexEquiv_apply]
    change (eₛ i).val = (j (j.symm (s (eₛ i)))).val
    rw [j.apply_symm_apply]
    rfl
  · intro i j
    have hp := (E.toHom.pairingIn_indexEquiv ℤ i j).symm
    change P.pairingIn ℤ i j = Q'.pairingIn ℤ (E.indexEquiv i) (E.indexEquiv j) at hp
    rw [hp, TauCeti.pairingIn_rootPairingBaseChange]
    exact (by
      simpa using Q.algebraMap_pairingIn ℤ (E.indexEquiv i) (E.indexEquiv j) :
        Q.pairingIn ℤ (E.indexEquiv i) (E.indexEquiv j) = Q.pairing (E.indexEquiv i) (E.indexEquiv j)).trans
      (f4SimplyConnectedRootDatum_pairing _ _)
  · intro i j
    have hr := E.toHom.indexEquiv_reflectionPerm i j
    change E.indexEquiv (P.reflectionPerm i j) = Q'.reflectionPerm (E.indexEquiv i) (E.indexEquiv j) at hr
    rw [hr, TauCeti.reflectionPerm_rootPairingBaseChange]
    exact f4SimplyConnectedRootDatum_reflectionPerm _ _


open scoped Classical in
set_option maxRecDepth 8192 in
/-- Reduction modulo two of the coroot reflection formula in the pinned
type F₄ coordinates.

Blueprint: root_data.f4_short_root_transport
-/
theorem f4_coroot_sign_reflection (i j : Fin 48) :
    (fun k : Fin 4 ↦ (f4Coroot (f4ReflectionIndex j i) k : ZMod 2)) =
      if Even (f4Root j ⬝ᵥ f4Coroot i) then
        (fun k : Fin 4 ↦ (f4Coroot i k : ZMod 2))
      else (fun k : Fin 4 ↦ (f4Coroot j k : ZMod 2) + (f4Coroot i k : ZMod 2)) := by
  let P := f4SimplyConnectedRootDatum
  have h := (P.coroot_reflectionPerm j i).trans (P.coreflection_apply_coroot j i)
  change f4SimplyConnectedRootDatum.coroot (f4SimplyConnectedRootDatum.reflectionPerm j i) =
    f4SimplyConnectedRootDatum.coroot i -
      f4SimplyConnectedRootDatum.pairing j i • f4SimplyConnectedRootDatum.coroot j at h
  simp only [f4SimplyConnectedRootDatum_reflectionPerm, f4SimplyConnectedRootDatum_coroot,
    f4SimplyConnectedRootDatum_pairing] at h
  rcases Int.even_or_odd (f4Root j ⬝ᵥ f4Coroot i) with he | ho
  · rw [if_pos he]
    funext k
    have hk := congrFun h k
    simp only [Pi.sub_apply, zsmul_eq_mul, Pi.mul_apply, Pi.intCast_apply] at hk
    change f4Coroot (f4ReflectionIndex j i) k =
      f4Coroot i k - (f4Root j ⬝ᵥ f4Coroot i) * f4Coroot j k at hk
    rw [hk, Int.cast_sub, Int.cast_mul, he.intCast_zmod_two, zero_mul, sub_zero]
  · rw [if_neg (Int.not_even_iff_odd.mpr ho)]
    funext k
    have hk := congrFun h k
    simp only [Pi.sub_apply, zsmul_eq_mul, Pi.mul_apply, Pi.intCast_apply] at hk
    change f4Coroot (f4ReflectionIndex j i) k =
      f4Coroot i k - (f4Root j ⬝ᵥ f4Coroot i) * f4Coroot j k at hk
    rw [hk, Int.cast_sub, Int.cast_mul, ho.intCast_zmod_two, one_mul, ZModModule.sub_eq_add,
      add_comm]


end Langlands.RootData
