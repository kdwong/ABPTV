import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.InnerDominantBound

/-! # Uniqueness of a dominant representative of a real inner orbit -/

noncomputable section

open LieAlgebra LieModule Module RootPairing
open scoped Classical

namespace Langlands.HarishChandra.Jacquet

open RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {s : Type u} [LieRing s] [LieAlgebra ℂ s] [Module.Finite ℂ s] [IsKilling ℂ s]
  (t : LieSubalgebra ℂ s) [t.IsCartanSubalgebra] (B : (IsKilling.rootSystem t).Base)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1900000 in
/-- Uniqueness in the closed chamber. No regularity assumption is required.

Blueprint: harish_chandra.inner_dominant_cartan
-/
theorem inner_dominant_cartan {H H' : t} (a : s ≃ₗ[ℂ] s) (ha : a ∈ innerGroup s)
    (he : a H = H') (hp : ∀ i ∈ B.support, 0 ≤ (i.1 H).re)
    (hp' : ∀ i ∈ B.support, 0 ≤ (i.1 H').re)
    (hr : ∀ i : t.root, ∃ r : ℝ, i.1 H = (r : ℂ))
    (hr' : ∀ i : t.root, ∃ r : ℝ, i.1 H' = (r : ℂ)) : H = H' := by
  let P := IsKilling.rootSystem t
  let d := B.toCoweightBasis
  have hc (j : B.support) : (d.repr H j).re = (d.repr H' j).re := by
    let χ := d.dualBasis j
    have hχ (i : B.support) : ∃ m : ℕ, χ (IsKilling.coroot i.1.1) = (m : ℂ) := by
      refine ⟨if i = j then 1 else 0,?_⟩
      have h : d i = IsKilling.coroot i.1.1 := B.toCoweightBasis_apply i
      rw [← h]
      simpa only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero] using
        (Basis.dualBasis_apply_self (b := d) j i)
    rw [← Basis.dualBasis_apply,← Basis.dualBasis_apply]
    exact le_antisymm (inner_dominant_bound t B a ha he hp' χ hχ)
      (inner_dominant_bound t B a⁻¹ ((innerGroup s).inv_mem ha)
        (H := H') (H' := H) (by rw [← he]; exact a.symm_apply_apply H) hp χ hχ)
  have hreal (k : t.root) (T : t) :
      (P.root k T).re = ∑ i, (d.repr T i).re * (P.pairingIn ℤ k i.val : ℝ) := by
    conv_lhs => rw [← d.sum_repr T,map_sum,Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : P.root k (d i) = (P.pairingIn ℤ k i.val : ℂ) := by
      rw [show d i = P.coroot i.val from B.toCoweightBasis_apply i]
      change P.pairing k i.val = algebraMap ℤ ℂ (P.pairingIn ℤ k i.val)
      rw [P.algebraMap_pairingIn]
    rw [map_smul,hi,smul_eq_mul,Complex.mul_re,Complex.intCast_re,
      Complex.intCast_im,mul_zero,sub_zero]
  have heval : Dual.eval ℂ t H = Dual.eval ℂ t H' := by
    apply B.toWeightBasis.ext
    intro i
    rw [B.toWeightBasis_apply]
    have h : (P.root i.val H).re = (P.root i.val H').re := by
      rw [hreal,hreal]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hc]
    obtain ⟨r,hr⟩ := hr i.val
    obtain ⟨r',hr'⟩ := hr' i.val
    change (i.val.1 H).re = (i.val.1 H').re at h
    rw [hr,hr',Complex.ofReal_re,Complex.ofReal_re] at h
    exact hr.trans (h ▸ hr'.symm)
  exact (Module.Free.chooseBasis ℂ t).eval_injective heval

end Langlands.HarishChandra.Jacquet
