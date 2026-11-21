import LanglandsLean.RepresentationTheory.RealCoveringGroups.OppositeHarishChandraWeyl
import Mathlib.LinearAlgebra.Dual.Basis

/-!
# Integral and dominant Cartan weights

The simple coroot values define the integral weight lattice. Every
Weyl orbit in this lattice has a dominant integral representative.
-/

noncomputable section

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g] [IsKilling ℂ g]
  (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]
  (b : (IsKilling.rootSystem h).Base)

/-- The integral weight lattice defined by the simple coroots.

Blueprint: unitary_shimura.infinitesimal_character
-/
def integralCartanWeights : Submodule ℤ (Module.Dual ℂ h) where
  carrier := {ξ | ∀ i : b.support, ∃ m : ℤ, ξ (IsKilling.coroot i.1.1) = (m : ℂ)}
  zero_mem' := fun _ ↦ ⟨0, by simp⟩
  add_mem' := by
    intro x y hx hy i
    obtain ⟨p, hp⟩ := hx i
    obtain ⟨q, hq⟩ := hy i
    exact ⟨p + q, by rw [LinearMap.add_apply, hp, hq, Int.cast_add]⟩
  smul_mem' := by
    intro a x hx i
    obtain ⟨p, hp⟩ := hx i
    refine ⟨a * p, ?_⟩
    change (Module.Dual.eval ℂ h (IsKilling.coroot i.1.1)) (a • x) = _
    rw [map_zsmul]
    change a • x (IsKilling.coroot i.1.1) = _
    rw [hp, zsmul_eq_mul, Int.cast_mul]

set_option backward.isDefEq.respectTransparency false in
/-- The roots have integral simple coroot values.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem root_mem_integralCartanWeights (a : h.root) :
    (a.1 : Module.Dual ℂ h) ∈ integralCartanWeights h b := by
  let P := IsKilling.rootSystem h
  intro i
  refine ⟨P.pairingIn ℤ a i.1, ?_⟩
  change P.pairing a i.1 = algebraMap ℤ ℂ (P.pairingIn ℤ a i.1)
  rw [P.algebraMap_pairingIn]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 700000 in
/-- The basis dual to the simple coroot basis belongs to the integral weight lattice.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem simple_coroot_dualBasis_mem_integralCartanWeights (j : b.support) :
    letI : DecidableEq b.support := Classical.decEq _
    b.toCoweightBasis.dualBasis j ∈ integralCartanWeights h b := by
  letI : DecidableEq b.support := Classical.decEq _
  intro i
  refine ⟨if i = j then 1 else 0, ?_⟩
  have he : b.toCoweightBasis i = IsKilling.coroot i.1.1 := b.toCoweightBasis_apply i
  rw [← he]
  simpa only [Int.cast_ite, Int.cast_one, Int.cast_zero] using
    (Module.Basis.dualBasis_apply_self (b := b.toCoweightBasis) j i)

set_option backward.isDefEq.respectTransparency false in
/-- The integral weight lattice is Weyl invariant.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem weyl_mem_integralCartanWeights
    (w : (IsKilling.rootSystem h).weylGroup)
    {ξ : Module.Dual ℂ h} (hξ : ξ ∈ integralCartanWeights h b) :
    RootPairing.Equiv.weightHom (IsKilling.rootSystem h) w.1 ξ ∈ integralCartanWeights h b := by
  let P := IsKilling.rootSystem h
  let L := integralCartanWeights h b
  have hs (i : b.support) (η : Module.Dual ℂ h) (hη : η ∈ L) :
      RootPairing.Equiv.weightHom P (RootPairing.weylGroup.ofIdx P i.1).1 η ∈ L := by
    obtain ⟨m, hm⟩ := hη i
    change (RootPairing.Equiv.reflection P i.1).weightEquiv P P η ∈ L
    rw [RootPairing.Equiv.reflection_weightEquiv, P.reflection_apply]
    change η - η (IsKilling.coroot i.1.1) • (i.1.1 : Module.Dual ℂ h) ∈ L
    rw [hm, Int.cast_smul_eq_zsmul]
    exact L.sub_mem hη (L.smul_mem m (root_mem_integralCartanWeights h b i.1))
  obtain ⟨l, rfl⟩ := TauCeti.exists_wordProd_eq P b w
  induction l with
  | nil => simpa using hξ
  | cons i l ih =>
    rw [TauCeti.wordProd_cons]
    change RootPairing.Equiv.weightHom P
      ((RootPairing.weylGroup.ofIdx P i.1).1 * (TauCeti.wordProd P b l).1) ξ ∈ L
    rw [map_mul]
    exact hs i _ ih

set_option backward.isDefEq.respectTransparency false in
/-- Every integral weight admits a dominant Weyl translate.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem exists_weyl_dominant_of_integralCartanWeight
    (T : h) (hT : ∀ i : b.support, 0 < (i.1.1 T).re)
    (ξ : Module.Dual ℂ h) (hξ : ξ ∈ integralCartanWeights h b) :
    ∃ w : (IsKilling.rootSystem h).weylGroup,
      let η := RootPairing.Equiv.weightHom (IsKilling.rootSystem h) w.1 ξ
      ∀ i : b.support, ∃ m : ℕ, η (IsKilling.coroot i.1.1) = (m : ℂ) := by
  classical
  let P := IsKilling.rootSystem h
  have := RootPairing.finite_weylGroup P
  let : Fintype P.weylGroup := Fintype.ofFinite _
  let value (w : P.weylGroup) := ((RootPairing.Equiv.weightHom P w.1 ξ) T).re
  obtain ⟨w, _, hw⟩ := Finset.exists_max_image Finset.univ value ⟨1, Finset.mem_univ _⟩
  let η := RootPairing.Equiv.weightHom P w.1 ξ
  have hi := weyl_mem_integralCartanWeights h b w hξ
  refine ⟨w, fun i ↦ ?_⟩
  obtain ⟨m, hm⟩ := hi i
  let s := RootPairing.weylGroup.ofIdx P i.1
  have hle := hw (s * w) (Finset.mem_univ _)
  change (RootPairing.Equiv.weightHom P ((s : RootPairing.Aut P) * w.1) ξ T).re ≤ (η T).re at hle
  rw [map_mul, LinearEquiv.mul_apply] at hle
  change (((RootPairing.Equiv.reflection P i.1).weightEquiv P P η) T).re ≤ (η T).re at hle
  rw [RootPairing.Equiv.reflection_weightEquiv, P.reflection_apply] at hle
  change (η T - η (IsKilling.coroot i.1.1) * i.1.1 T).re ≤ (η T).re at hle
  rw [hm, Complex.sub_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    zero_mul, sub_zero] at hle
  have hm' : 0 ≤ m := by
    by_contra! hn
    have hmn : (m : ℝ) < 0 := by exact_mod_cast hn
    have hprod := mul_neg_of_neg_of_pos hmn (hT i)
    linarith
  refine ⟨m.toNat, ?_⟩
  rw [hm, ← Int.cast_natCast, Int.toNat_of_nonneg hm']

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- Dominant integral weights admit a natural height that strictly
decreases when a nonempty sum of negative roots is added.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem exists_height_for_dominantCartanWeights
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (H : h)
    (b : (IsKilling.rootSystem h).Base)
    (hpos : ∀ a : h.root, b.IsPos a ↔ 0 < (a.1 H).re) :
    let P := IsKilling.rootSystem h
    let D := {ξ : Module.Dual ℂ h // ∀ i : b.support, ∃ m : ℕ, ξ (IsKilling.coroot i.1.1) = (m : ℂ)}
    ∃ height : D → ℕ,
      (∀ ξ ∈ integralCartanWeights h b, ∃ (d : D) (w : P.weylGroup),
        RootPairing.Equiv.weightHom P w.1 d.1 = ξ) ∧
      ∀ (d e : D) (xs : List h.root), (∀ a ∈ xs, (a.1 H).re < 0) →
        e.1 = d.1 + (xs.map fun a ↦ (a.1 : Module.Dual ℂ h)).sum →
        e = d ∨ height e < height d := by
  classical
  intro P D
  obtain ⟨T, hT, hnum⟩ := exists_cartan_element_for_dominant_integral_height h b
  have hN (d : D) : ∃ n : ℕ, d.1 T = (n : ℂ) := hnum d.1 d.2
  let height (d : D) : ℕ := Nat.find (hN d)
  have hh (d : D) : d.1 T = (height d : ℂ) := Nat.find_spec (hN d)
  have hsimple (i : b.support) : 0 < (i.1.1 T).re := by rw [hT i]; norm_num
  have hposT (i : h.root) (hi : b.IsPos i) : 0 < (P.root i T).re := by
    refine hi.induction_on_add (p := fun a : h.root ↦ 0 < (P.root a T).re) (fun j hj ↦ hsimple ⟨j, hj⟩) ?_
    intro j k l he hj hk
    rw [he, LinearMap.add_apply, Complex.add_re]
    exact add_pos hj (hsimple ⟨k, hk⟩)
  have hnegT (i : h.root) (hi : (i.1 H).re < 0) : (P.root i T).re < 0 := by
    let a := P.reflectionPerm i i
    have ha : P.root a = -P.root i := (P.root_reflectionPerm i i).trans (P.reflection_apply_self i)
    have hpa : b.IsPos a := (hpos a).mpr (by
      change 0 < (P.root a H).re
      rw [ha, LinearMap.neg_apply, Complex.neg_re]
      exact neg_pos.mpr hi)
    have ht := hposT a hpa
    rw [ha, LinearMap.neg_apply, Complex.neg_re] at ht
    exact neg_pos.mp ht
  refine ⟨height, ?_, ?_⟩
  · intro ξ hξ
    obtain ⟨w, hw⟩ := exists_weyl_dominant_of_integralCartanWeight h b T hsimple ξ hξ
    refine ⟨⟨RootPairing.Equiv.weightHom P w.1 ξ, hw⟩, w⁻¹, ?_⟩
    change RootPairing.Equiv.weightHom P w.1⁻¹ (RootPairing.Equiv.weightHom P w.1 ξ) = ξ
    rw [map_inv]
    exact (RootPairing.Equiv.weightHom P w.1).symm_apply_apply ξ
  · intro d e xs hn he
    cases xs with
    | nil =>
      left
      apply Subtype.ext
      simpa using he
    | cons a xs =>
      right
      have hsum (ys : List h.root) (hy : ∀ i ∈ ys, (i.1 H).re < 0) :
          ((ys.map fun i ↦ (P.root i T).re).sum) ≤ 0 := by
        induction ys with
        | nil => simp
        | cons j ys ih =>
          simp only [List.map_cons, List.sum_cons]
          exact add_nonpos (hnegT j (hy j (by simp))).le (ih (fun i hi ↦ hy i (by simp [hi])))
      have hstrict : (((a :: xs).map fun i ↦ (P.root i T).re).sum) < 0 :=
        add_neg_of_neg_of_nonpos (hnegT a (hn a (by simp))) (hsum xs (fun i hi ↦ hn i (by simp [hi])))
      let L := Complex.reLm.toAddMonoidHom.comp (Module.Dual.eval ℂ h T).toAddMonoidHom
      have h := congrArg L he
      change L e.1 = L (d.1 + ((a :: xs).map P.root).sum) at h
      rw [map_add, map_list_sum, List.map_map] at h
      change (e.1 T).re = (d.1 T).re + (((a :: xs).map fun i ↦ (P.root i T).re).sum) at h
      rw [hh, hh, Complex.natCast_re, Complex.natCast_re] at h
      exact_mod_cast (show (height e : ℝ) < (height d : ℝ) by linarith)

end Langlands.RealCoveringGroups
