/-
Adapted from Mathlib/Algebra/Lie/Basis/Base.lean and
Mathlib/Algebra/Lie/Weights/RootSystem.lean at revision
6b7abb3c7686292736be2955bd3eb9ebf63b456a.
Copyright (c) 2026 Oliver Nash. All rights reserved.
Copyright (c) 2024 Andrew Yang. All rights reserved.
Licensed under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0).
-/
module

public import Mathlib.Algebra.Lie.Basis.Prod
public import Mathlib.Algebra.Lie.CartanCriterion
public import Mathlib.Algebra.Lie.Weights.IsSimple
public import Mathlib.Algebra.Lie.Weights.RootSystem
public import Mathlib.LinearAlgebra.RootSystem.CartanMatrix
public import TauCeti.LinearAlgebra.RootSystem.Isomorphism

-- Use the paired subalgebra and its projections to compute the comparison on coroots.
import all Mathlib.Algebra.Lie.Basis.Prod

/-! # Lie bases from the simple roots of a splitting Cartan -/

@[expose] public section

noncomputable section

open Function LieAlgebra LieAlgebra.IsKilling LieModule LieSubalgebra Matrix Module Set
open Module.End

namespace Langlands.RootData

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  [IsTriangularizable K H L]

private theorem cartan_eq_lieSpan_simpleCoroots [IsKilling K L]
    (b : (rootSystem H).Base) :
    H = lieSpan K L (range fun i : b.support ↦ ((rootSystem H).coroot i : L)) := by
  suffices lieSpan K H (range fun i : b.support ↦ (rootSystem H).coroot i) = ⊤ by
    refine le_antisymm ?_ ?_
    · rw [← H.comap_lieSpan_range_eq] at this
      intro x hx
      have h : (⟨x, hx⟩ : H) ∈ (⊤ : LieSubalgebra K H) := by simp
      rw [← this] at h
      exact h
    · simp_rw [lieSpan_le, Set.range_subset_iff, Subtype.coe_prop, implies_true]
  simp_rw [← RootPairing.Base.toCoweightBasis_apply, ← LieSubalgebra.toSubmodule_inj,
    top_toSubmodule, eq_top_iff, ← b.toCoweightBasis.span_eq]
  exact submodule_span_le_lieSpan

private theorem exists_rootSpace_bracket_ne_zero_of_triple [IsKilling K L]
    {α β : Weight K H L} (hα : α.IsNonZero) (hab : rootSpace H (α + β) ≠ ⊥)
    {e f : L} (t : IsSl2Triple (coroot α : L) e f)
    (he : e ∈ rootSpace H α) (hf : f ∈ rootSpace H (-α)) :
    ∃ y ∈ rootSpace H β, ⁅e, y⁆ ≠ 0 := by
  obtain ⟨x, hx, hx₀⟩ := (chainTop α β).exists_ne_zero
  refine ⟨(toEnd K L L f ^ chainTopCoeff α β) x, ?_, ?_⟩
  · have h : chainTopCoeff α β • (-⇑α) + chainTop α β = β := by
      rw [coe_chainTop', smul_neg]
      abel
    rw [← h]
    exact toEnd_pow_apply_mem hf hx _
  · have hq : 0 < chainTopCoeff α β := by
      have h := (rootSpace_zsmul_add_ne_bot_iff α β hα 1).mp (by rwa [one_smul])
      exact_mod_cast h.1
    obtain ⟨n, hn⟩ : ∃ n, chainTopCoeff α β = n + 1 := ⟨chainTopCoeff α β - 1, by omega⟩
    have hp : t.HasPrimitiveVectorWith x (chainLength α β : K) := by
      refine ⟨hx₀, (chainLength_smul α β hx).symm, ?_⟩
      have h := lie_mem_genWeightSpace_of_mem_genWeightSpace he hx
      rwa [genWeightSpace_add_chainTop α β hα] at h
    rw [hn, hp.lie_e_pow_succ_toEnd_f n]
    have hlen := chainTopCoeff_le_chainLength α β
    refine smul_ne_zero (mul_ne_zero (Nat.cast_add_one_ne_zero n) ?_)
      (hp.pow_toEnd_f_ne_zero_of_eq_nat rfl (by omega))
    rw [sub_ne_zero, Nat.cast_injective.ne_iff]
    omega

private theorem rootSpace_le_of_nonzero_mem [IsKilling K L] (S : LieSubalgebra K L)
    (α : Weight K H L) (hα : α.IsNonZero) {x : L}
    (hx : x ∈ rootSpace H α) (hx₀ : x ≠ 0) (hxS : x ∈ S) :
    (rootSpace H α).toSubmodule ≤ S.toSubmodule := by
  let u : rootSpace H α := ⟨x, hx⟩
  have hu : u ≠ 0 := fun h ↦ hx₀ (congrArg Subtype.val h)
  intro y hy
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' u hu).mp
    (finrank_rootSpace_eq_one α hα) ⟨y, hy⟩
  have hxy : c • x = y := congrArg Subtype.val hc
  exact hxy ▸ S.smul_mem c hxS

private theorem reflection_self_weight [IsKilling K L] (i : H.root) :
    ((rootSystem H).reflectionPerm i i).val = -i.val := by
  apply DFunLike.ext
  intro x
  have h : (rootSystem H).root ((rootSystem H).reflectionPerm i i) = -(rootSystem H).root i := by
    rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
  exact LinearMap.congr_fun h x

private theorem rootSpace_le_of_add_simple [IsKilling K L] (S : LieSubalgebra K L)
    {i j k : H.root} (hk : (rootSystem H).root k = (rootSystem H).root i + (rootSystem H).root j)
    {e f : L} (t : IsSl2Triple ((rootSystem H).coroot j : L) e f)
    (he : e ∈ rootSpace H (j.val : H → K)) (hf : f ∈ rootSpace H (-j.val : Weight K H L))
    (heS : e ∈ S) (hi : (rootSpace H i.val).toSubmodule ≤ S.toSubmodule) :
    (rootSpace H k.val).toSubmodule ≤ S.toSubmodule := by
  have hsum : (k.val : H → K) = (j.val : H → K) + (i.val : H → K) := by
    funext x
    simpa only [rootSystem_root_apply, LinearMap.add_apply, Weight.toLinear_apply,
      Pi.add_apply, add_comm] using LinearMap.congr_fun hk x
  have hne : rootSpace H ((j.val : H → K) + i.val) ≠ ⊥ :=
    hsum ▸ k.val.genWeightSpace_ne_bot
  obtain ⟨y, hy, hy₀⟩ := exists_rootSpace_bracket_ne_zero_of_triple (H.isNonZero_coe_root j) hne
    t he hf
  have hm : ⁅e, y⁆ ∈ rootSpace H k.val := by
    rw [hsum]
    exact lie_mem_genWeightSpace_of_mem_genWeightSpace he hy
  exact rootSpace_le_of_nonzero_mem S _ (H.isNonZero_coe_root k) hm hy₀ (S.lie_mem heS (hi hy))

/-- A Lie subalgebra containing the positive simple root vectors of
normalized triples contains every positive root space.

Blueprint: root_data.split_cartan_lie_basis
-/
theorem positive_rootSpace_le_of_simpleRootVectors_mem [IsKilling K L]
    (b : (rootSystem H).Base) (S : LieSubalgebra K L) (e f : b.support → L)
    (t : ∀ i : b.support, IsSl2Triple ((rootSystem H).coroot i : L) (e i) (f i))
    (he : ∀ i : b.support, e i ∈ rootSpace H (i.val.val : H → K))
    (hf : ∀ i : b.support, f i ∈ rootSpace H (-i.val.val : Weight K H L))
    (heS : ∀ i, e i ∈ S) {α : H.root} (hα : b.IsPos α) :
    (rootSpace H α.val).toSubmodule ≤ S.toSubmodule := by
  refine hα.induction_on_add
    (p := fun i ↦ (rootSpace H i.val).toSubmodule ≤ S.toSubmodule) ?_ ?_
  · intro j hj
    let s : b.support := ⟨j, hj⟩
    exact rootSpace_le_of_nonzero_mem S _ (H.isNonZero_coe_root j) (he s) (t s).e_ne_zero (heS s)
  · intro i j k hk hi hj
    let s : b.support := ⟨j, hj⟩
    exact rootSpace_le_of_add_simple S hk (t s) (he s) (hf s) (heS s) hi

set_option maxHeartbeats 1200000 in
/-- The positive and negative simple-root vectors of normalized triples
generate the Lie algebra.

Blueprint: root_data.split_cartan_lie_basis
-/
theorem lieSpan_simpleRootVectors_eq_top [IsKilling K L] (b : (rootSystem H).Base)
    (e f : b.support → L)
    (t : ∀ i : b.support, IsSl2Triple ((rootSystem H).coroot i : L) (e i) (f i))
    (he : ∀ i : b.support, e i ∈ rootSpace H (i.val.val : H → K))
    (hf : ∀ i : b.support, f i ∈ rootSpace H (-i.val.val : Weight K H L)) :
    lieSpan K L (range e ∪ range f) = ⊤ := by
  let S := lieSpan K L (range e ∪ range f)
  have heS (i : b.support) : e i ∈ S := subset_lieSpan (Or.inl ⟨i, rfl⟩)
  have hfS (i : b.support) : f i ∈ S := subset_lieSpan (Or.inr ⟨i, rfl⟩)
  have hH : H ≤ S := by
    rw [cartan_eq_lieSpan_simpleCoroots b, lieSpan_le]
    rintro _ ⟨i, rfl⟩
    change ((rootSystem H).coroot i : L) ∈ S
    rw [← (t i).lie_e_f]
    exact S.lie_mem (heS i) (hfS i)
  have hl (i : H.root) :
      (rootSpace H i.val).toSubmodule ≤ S.toSubmodule ∧
      (rootSpace H (-i.val : Weight K H L)).toSubmodule ≤ S.toSubmodule := by
    refine b.induction_add i (p := fun j ↦
      (rootSpace H j.val).toSubmodule ≤ S.toSubmodule ∧
      (rootSpace H (-j.val : Weight K H L)).toSubmodule ≤ S.toSubmodule) ?_ ?_ ?_
    · intro j hj
      rw [reflection_self_weight j, neg_neg]
      exact hj.symm
    · intro j hj
      let k : b.support := ⟨j, hj⟩
      have hj₀ := H.isNonZero_coe_root j
      exact ⟨rootSpace_le_of_nonzero_mem S _ hj₀ (he k) (t k).e_ne_zero (heS k),
        rootSpace_le_of_nonzero_mem S _ hj₀.neg (hf k) (t k).f_ne_zero (hfS k)⟩
    · intro i j k hk hi hj
      let s : b.support := ⟨j, hj⟩
      have hsum : (k.val : H → K) = (j.val : H → K) + (i.val : H → K) := by
        funext x
        simpa only [rootSystem_root_apply, LinearMap.add_apply, Weight.toLinear_apply,
          Pi.add_apply, add_comm] using LinearMap.congr_fun hk x
      have hsum' : (-(k.val : Weight K H L) : H → K) =
          (-(j.val : Weight K H L) : H → K) + (-(i.val : Weight K H L) : H → K) := by
        simpa only [Weight.coe_neg, neg_add] using congrArg Neg.neg hsum
      have hj₀ := H.isNonZero_coe_root j
      have hk₀ := H.isNonZero_coe_root k
      constructor
      · exact rootSpace_le_of_add_simple S hk (t s) (he s) (hf s) (heS s) hi.1
      · have hne : rootSpace H
            ((-(j.val : Weight K H L) : H → K) + (-i.val : Weight K H L)) ≠ ⊥ :=
          hsum' ▸ (-k.val).genWeightSpace_ne_bot
        have ht : IsSl2Triple (coroot (-j.val) : L) (f s) (e s) := by
          rw [coroot_neg]
          exact (t s).symm
        obtain ⟨y, hy, hy₀⟩ := exists_rootSpace_bracket_ne_zero_of_triple hj₀.neg hne ht
          (hf s) (by simpa only [Weight.coe_neg, neg_neg] using he s)
        have hm : ⁅f s, y⁆ ∈ rootSpace H (-k.val : Weight K H L) := by
          rw [Weight.coe_neg, hsum']
          exact lie_mem_genWeightSpace_of_mem_genWeightSpace (hf s) hy
        exact rootSpace_le_of_nonzero_mem S _ hk₀.neg hm hy₀ (S.lie_mem (hfS s) (hi.2 hy))
  change S = ⊤
  rw [eq_top_iff, ← toSubmodule_le_toSubmodule, top_toSubmodule,
    ← LieSubmodule.top_toSubmodule (L := H), ← cartan_sup_iSup_rootSpace_eq_top H]
  simp only [LieSubmodule.sup_toSubmodule, LieSubmodule.iSup_toSubmodule, sup_le_iff, iSup_le_iff]
  exact ⟨hH, fun (α : Weight K H L) (hα : α.IsNonZero) ↦ (hl ⟨α, by simpa⟩).1⟩

set_option maxHeartbeats 1200000 in
/-- Prescribed simple root triples give a Lie algebra basis with the
Cartan matrix of the given root-system base.

Blueprint: root_data.split_cartan_lie_basis
-/
theorem exists_lieBasis_of_simpleRootTriples [IsKilling K L] (b : (rootSystem H).Base)
    (e f : b.support → L)
    (t : ∀ i : b.support, IsSl2Triple ((rootSystem H).coroot i : L) (e i) (f i))
    (he : ∀ i, e i ∈ rootSpace H (i.val.val : H → K))
    (hf : ∀ i, f i ∈ rootSpace H (-i.val.val : Weight K H L)) :
    ∃ B : LieAlgebra.Basis b.support H, B.A = b.cartanMatrix ∧
      (∀ i, B.h i = ((rootSystem H).coroot i : L)) ∧ B.e = e ∧ B.f = f := by
  let B : LieAlgebra.Basis b.support H :=
    { A := b.cartanMatrix
      h i := (rootSystem H).coroot i
      e := e
      f := f
      cartan_eq_lieSpan := cartan_eq_lieSpan_simpleCoroots b
      span_ef := lieSpan_simpleRootVectors_eq_top b e f t he hf
      linInd := b.linearIndepOn_coroot.map_injOn H.incl.toLinearMap (by simp)
      nondegen := b.cartanMatrix_nondegenerate
      sl2 := t
      lie_h_h := by simp [← coe_bracket, trivial_lie_zero]
      lie_h_e i j := by
        have hcast : (b.cartanMatrix i j : K) = algebraMap ℤ K (b.cartanMatrix i j) := by simp
        rw [← LieSubalgebra.coe_bracket_of_module, lie_eq_smul_of_mem_rootSpace (he i),
          ← Int.cast_smul_eq_zsmul K, hcast, RootPairing.Base.algebraMap_cartanMatrixIn_apply]
        rfl
      lie_h_f i j := by
        have hcast : (b.cartanMatrix i j : K) = algebraMap ℤ K (b.cartanMatrix i j) := by simp
        rw [neg_smul, ← LieSubalgebra.coe_bracket_of_module, lie_eq_smul_of_mem_rootSpace (hf i),
          ← Int.cast_smul_eq_zsmul K, hcast, RootPairing.Base.algebraMap_cartanMatrixIn_apply]
        change (-((i.val.val : H → K) ((rootSystem H).coroot j))) • f i = _
        rw [neg_smul]
        rfl
      lie_e_f_ne i j hij := by
        let χ : H → K := (i.val.val : H → K) - j.val.val
        have hχ : χ ≠ 0 := by
          intro hχ
          have h : (i.val.val : H → K) = j.val.val := sub_eq_zero.mp hχ
          exact hij (Subtype.ext (Subtype.ext (DFunLike.ext' h)))
        have hbot : rootSpace H χ = ⊥ := by
          by_contra hbot
          let β : Weight K H L := ⟨χ, hbot⟩
          have hβ : β.IsNonZero := hχ
          let k : H.root := ⟨β, by simpa using hβ⟩
          apply b.sub_notMem_range_root i.property j.property
          exact ⟨k, by ext x; rfl⟩
        have hm : ⁅e i, f j⁆ ∈ rootSpace H χ := by
          change ⁅e i, f j⁆ ∈ rootSpace H ((i.val.val : H → K) - j.val.val)
          rw [sub_eq_add_neg]
          exact lie_mem_genWeightSpace_of_mem_genWeightSpace (he i) (hf j)
        simpa only [hbot, LieSubmodule.mem_bot] using hm }
  exact ⟨B, rfl, fun _ ↦ rfl, rfl, rfl⟩

/-- A root-system base supplies a Lie algebra basis with the same Cartan
matrix and the prescribed simple coroots.

Blueprint: root_data.split_cartan_lie_basis
-/
theorem exists_lieBasis_of_rootSystemBase [IsKilling K L] (b : (rootSystem H).Base) :
    ∃ B : LieAlgebra.Basis b.support H, B.A = b.cartanMatrix ∧
      ∀ i, B.h i = ((rootSystem H).coroot i : L) := by
  have hnonzero (i : b.support) : i.val.val.IsNonZero := H.isNonZero_coe_root i
  choose h e f t he hf using fun i ↦ exists_isSl2Triple_of_weight_isNonZero (hnonzero i)
  have hh (i : b.support) : h i = ((rootSystem H).coroot i : L) :=
    (t i).h_eq_coroot (hnonzero i) (he i) (hf i)
  simp_rw [hh] at t
  obtain ⟨B, hA, hH, _, _⟩ := exists_lieBasis_of_simpleRootTriples b e f t he hf
  exact ⟨B, hA, hH⟩

omit [H.IsCartanSubalgebra] [IsTriangularizable K H L] in
/-- A matching of the Cartan matrices of two bases of simple Lie
algebras extends to an isomorphism taking each of the prescribed
simple root triples to its counterpart.

Blueprint: root_data.split_cartan_lie_basis
-/
theorem exists_lieEquiv_of_reindex_preserving_simpleRootTriples
    {ι ι' L' : Type*} [Finite ι] [Finite ι']
    [LieRing L'] [LieAlgebra K L'] [FiniteDimensional K L']
    [LieAlgebra.IsSimple K L] [LieAlgebra.IsSimple K L']
    {H' : LieSubalgebra K L'} (B : LieAlgebra.Basis ι H) (B' : LieAlgebra.Basis ι' H')
    (u : ι ≃ ι') (hA : B.A.reindex u u = B'.A) :
    ∃ d : L ≃ₗ⁅K⁆ L', ∀ i,
      d (B.h i) = B'.h (u i) ∧ d (B.e i) = B'.e (u i) ∧ d (B.f i) = B'.f (u i) := by
  let l := LieAlgebra.Basis.prodEquivLeft u B B' hA
  let r := LieAlgebra.Basis.prodEquivRight u B B' hA
  have hd (z : B.prod u B') : (l.symm.trans r) z.val.1 = z.val.2 := by
    change r (l.symm (l z)) = r z
    rw [l.symm_apply_apply]
  refine ⟨l.symm.trans r, fun i ↦ ⟨?_, ?_, ?_⟩⟩
  · exact hd ⟨(B.h i, B'.h (u i)), LieAlgebra.Basis.h_mem_prod u B B' i⟩
  · exact hd ⟨(B.e i, B'.e (u i)), subset_lieSpan (Or.inl (Or.inr ⟨i, rfl⟩))⟩
  · exact hd ⟨(B.f i, B'.f (u i)), subset_lieSpan (Or.inr ⟨i, rfl⟩)⟩

private theorem irreducible_of_equiv {k I I' V V' W W' : Type*} [Field k]
    [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']
    [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k W']
    (P : RootPairing I k V W) (Q : RootPairing I' k V' W') [P.IsIrreducible]
    (e : P.Equiv Q) : Q.IsIrreducible := by
  let E := e.weightEquiv P Q
  let : Nontrivial V := RootPairing.IsIrreducible.nontrivial P
  let : Nontrivial V' := E.toEquiv.symm.nontrivial
  apply RootPairing.IsIrreducible.mk' Q
  intro q hq hq₀
  have he (i : I) (x : V) :
      E (P.reflection i x) = Q.reflection (e.indexEquiv i) (E x) := by
    have hp := LinearMap.congr_fun
      (e.toHom.weight_coweight_transpose_apply P Q (Q.coroot (e.indexEquiv i))) x
    rw [e.toHom.coroot_coweightMap_apply P Q, Equiv.symm_apply_apply] at hp
    change Q.coroot' (e.indexEquiv i) (E x) = P.coroot' i x at hp
    rw [RootPairing.reflection_apply, RootPairing.reflection_apply, map_sub, map_smul, hp]
    rw [show E (P.root i) = Q.root (e.indexEquiv i) from e.toHom.root_weightMap_apply P Q i]
  let p := q.comap E.toLinearMap
  have hmap : p.map E.toLinearMap = q := Submodule.map_comap_eq_of_surjective E.surjective q
  have hp₀ : p ≠ ⊥ := by
    intro h
    apply hq₀
    rw [← hmap, h, Submodule.map_bot]
  have hp (i : I) : p ∈ invtSubmodule (P.reflection i) := by
    apply (mem_invtSubmodule_iff_mapsTo _).mpr
    intro x hx
    change E (P.reflection i x) ∈ q
    rw [he]
    exact (mem_invtSubmodule_iff_mapsTo _).mp (hq (e.indexEquiv i)) hx
  have htop := RootPairing.IsIrreducible.eq_top_of_invtSubmodule_reflection p hp hp₀
  rw [← hmap, htop, Submodule.map_top, LinearMap.range_eq_top.mpr E.surjective]

/-- Matching Cartan types give a Lie algebra isomorphism carrying the
specified splitting Cartan onto the specified splitting Cartan.

Blueprint: root_data.split_cartan_lie_basis
-/
theorem exists_lieEquiv_map_cartan_of_hasCartanType [LieAlgebra.IsSimple K L]
    {L' : Type*} [LieRing L'] [LieAlgebra K L'] [FiniteDimensional K L']
    [IsKilling K L'] {H' : LieSubalgebra K L'} [H'.IsCartanSubalgebra]
    [IsTriangularizable K H' L'] (b : (rootSystem H).Base) (b' : (rootSystem H').Base)
    (t : TauCeti.DynkinType) (ht : TauCeti.HasCartanType (rootSystem H) b t)
    (ht' : TauCeti.HasCartanType (rootSystem H') b' t) :
    ∃ d : L ≃ₗ⁅K⁆ L', H.map d.toLieHom = H' := by
  obtain ⟨r⟩ := TauCeti.nonempty_equiv_of_hasCartanType b b' t ht ht'
  have hirred := irreducible_of_equiv (rootSystem H) (rootSystem H') r
  let : LieAlgebra.IsSimple K L' := isSimple_iff_isIrreducible.mp hirred
  obtain ⟨B, hB, _⟩ := exists_lieBasis_of_rootSystemBase b
  obtain ⟨B', hB', _⟩ := exists_lieBasis_of_rootSystemBase b'
  obtain ⟨e, he⟩ := ht.exists_supportEquiv_cartanMatrix_eq ht'
  have hA : B.A.reindex e e = B'.A := by
    rw [hB, hB']
    ext i j
    simpa only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply] using
      (he (e.symm i) (e.symm j)).symm
  let d := LieAlgebra.Basis.equivOfReindex e B B' hA
  have hgen (i : b.support) : d (B.h i) = B'.h (e i) := by
    let z : B.prod e B' := ⟨(B.h i, B'.h (e i)), LieAlgebra.Basis.h_mem_prod e B B' i⟩
    let dl := LieAlgebra.Basis.prodEquivLeft e B B' hA
    let dr := LieAlgebra.Basis.prodEquivRight e B B' hA
    have hl : dl z = B.h i := rfl
    have hr : dr z = B'.h (e i) := rfl
    change dr (dl.symm (B.h i)) = B'.h (e i)
    rw [← hl, dl.symm_apply_apply, hr]
  have hspan : d '' range B.h = range B'.h := by
    ext y
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨e i, (hgen i).symm⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨i, rfl⟩ := e.surjective j
      exact ⟨B.h i, ⟨i, rfl⟩, hgen i⟩
  refine ⟨d, ?_⟩
  rw [B.cartan_eq_lieSpan, B'.cartan_eq_lieSpan, LieSubalgebra.map_lieSpan]
  exact congrArg (lieSpan K L') hspan

/-- A finite-dimensional simple Lie algebra and a Lie algebra with
nondegenerate Killing form are isomorphic if their splitting Cartans
have the same Cartan type.

Blueprint: root_data.split_cartan_lie_basis
-/
theorem nonempty_lieEquiv_of_hasCartanType [LieAlgebra.IsSimple K L]
    {L' : Type*} [LieRing L'] [LieAlgebra K L'] [FiniteDimensional K L']
    [IsKilling K L'] {H' : LieSubalgebra K L'} [H'.IsCartanSubalgebra]
    [IsTriangularizable K H' L'] (b : (rootSystem H).Base) (b' : (rootSystem H').Base)
    (t : TauCeti.DynkinType) (ht : TauCeti.HasCartanType (rootSystem H) b t)
    (ht' : TauCeti.HasCartanType (rootSystem H') b' t) :
    Nonempty (L ≃ₗ⁅K⁆ L') := by
  obtain ⟨d, _⟩ := exists_lieEquiv_map_cartan_of_hasCartanType b b' t ht ht'
  exact ⟨d⟩

end Langlands.RootData
