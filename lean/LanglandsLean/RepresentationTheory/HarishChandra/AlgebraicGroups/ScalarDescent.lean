import Mathlib.RingTheory.Adjoin.Field
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Scalar descent from the reduced tensor square -/

noncomputable section

open Polynomial
open scoped TensorProduct

namespace Langlands.HarishChandra.Orbit

variable {F B : Type*} [Field F] [CharZero F] [CommRing B] [Algebra F B] [IsReduced B]

omit [CharZero F] [IsReduced B] in
private theorem unique_root (x : B) (h : IsNilpotent (x ⊗ₜ[F] 1 - 1 ⊗ₜ[F] x))
    {L : Type*} [Field L] [Algebra F L] (u v : L)
    (hu : aeval u (minpoly F x) = 0) (hv : aeval v (minpoly F x) = 0) : u = v := by
  let S := Algebra.adjoin F ({x} : Set B)
  let e := AlgEquiv.adjoinSingletonEquivAdjoinRootMinpoly F x
  let y : S := e.symm (AdjoinRoot.root (minpoly F x))
  have hy : S.val y = x := AdjoinRoot.Minpoly.coe_toAdjoin_mk_X (R := F) (x := x)
  let i := Algebra.TensorProduct.map S.val S.val
  have hi : Function.Injective i :=
    _root_.TensorProduct.map_injective_of_flat_flat S.val.toLinearMap S.val.toLinearMap
      (fun _ _ h ↦ Subtype.ext h) (fun _ _ h ↦ Subtype.ext h)
  have hn : IsNilpotent (y ⊗ₜ[F] 1 - 1 ⊗ₜ[F] y) := by
    obtain ⟨n,hn⟩ := h
    refine ⟨n,hi ?_⟩
    rw [map_pow,map_zero,map_sub]
    simp only [i,Algebra.TensorProduct.map_tmul,map_one,hy,hn]
  let a (z : L) (hz : aeval z (minpoly F x) = 0) := Algebra.adjoin.liftSingleton F x z hz
  have ha (z : L) (hz : aeval z (minpoly F x) = 0) : a z hz y = z := by
    unfold a Algebra.adjoin.liftSingleton y e
    rw [AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,AlgEquiv.apply_symm_apply]
    exact AdjoinRoot.liftAlgHom_root _ (Algebra.ofId F L) z hz
  have ht := (hn.map (Algebra.TensorProduct.productMap (a u hu) (a v hv))).eq_zero
  rw [map_sub] at ht
  change (a u hu y * a v hv 1) - (a u hu 1 * a v hv y) = 0 at ht
  simpa only [ha,map_one,mul_one,one_mul,sub_eq_zero] using ht

set_option maxHeartbeats 600000 in
/-- If the two restrictions coincide on the reduced tensor square, the element
belongs to the ground field. No hypothesis of irreducibility is imposed.

Blueprint: harish_chandra.scalar_descent
-/
theorem scalar_of_nilpotent_difference (x : B)
    (h : IsNilpotent (x ⊗ₜ[F] 1 - 1 ⊗ₜ[F] x)) :
    ∃ c : F, x = algebraMap F B c := by
  nontriviality B
  let L := AlgebraicClosure F
  let j := algebraMap F L
  have hi : IsIntegral F x := by
    by_contra hi
    exact zero_ne_one (unique_root x h (0 : L) 1 (by rw [minpoly.eq_zero hi,map_zero])
      (by rw [minpoly.eq_zero hi,map_zero]))
  let p := minpoly F x
  have hp : p.Monic := minpoly.monic hi
  have hs := IsAlgClosed.splits (p.map j)
  have hd : (p.map j).degree ≠ 0 := by
    rw [degree_map]
    exact (minpoly.degree_pos hi).ne'
  obtain ⟨u,hu⟩ := hs.exists_eval_eq_zero hd
  have hm : (p.map j).Monic := hp.map j
  let n := (p.map j).roots.card
  have hr : (p.map j).roots = Multiset.replicate n u := by
    apply Multiset.eq_replicate_of_mem
    intro v hv
    have hv' := (mem_roots hm.ne_zero).mp hv
    exact unique_root x h v u ((eval_map_algebraMap p v).symm.trans hv')
      ((eval_map_algebraMap p u).symm.trans hu)
  have hpow : p.map j = (X - C u) ^ n := by
    have he := hs.eq_prod_roots_of_monic hm
    rw [hr,Multiset.map_replicate,Multiset.prod_replicate] at he
    exact he
  have hn : n ≠ 0 := by
    intro hn
    rw [hpow,hn,pow_zero,degree_one] at hd
    exact hd rfl
  let c := -(p.nextCoeff / (n : F))
  have hj : j c = u := by
    have he := congrArg Polynomial.nextCoeff hpow
    rw [nextCoeff_map j.injective,(monic_X_sub_C u).nextCoeff_pow,nextCoeff_X_sub_C,
      nsmul_eq_mul] at he
    unfold c
    rw [map_neg,map_div₀,map_natCast,he,mul_neg,neg_div,neg_neg,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn)]
  have he : p = (X - C c) ^ n := by
    apply Polynomial.map_injective j j.injective
    rw [hpow,Polynomial.map_pow,Polynomial.map_sub,map_X,map_C,hj]
  refine ⟨c,sub_eq_zero.mp (IsNilpotent.eq_zero ⟨n,?_⟩)⟩
  have ha : aeval x p = 0 := minpoly.aeval F x
  rw [he,map_pow,map_sub,aeval_X,aeval_C] at ha
  exact ha

end Langlands.HarishChandra.Orbit
