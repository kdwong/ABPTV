import LanglandsLean.RepresentationTheory.RealCoveringGroups.OppositeHarishChandraReflection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OppositeComplexChamber
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.RootSystem.BaseExists
import TauCeti.LinearAlgebra.RootSystem.SimpleReflections
import Mathlib.Tactic.Module

/-!
# Weyl invariance of opposite Harish–Chandra evaluation

The regular real functional on the complex Cartan dual selects the root
base and its half-sum. Translation by that half-sum identifies the affine
simple-reflection comparison with the Weyl action on normalized parameters.

Home node: `unitary_shimura.infinitesimal_character`.
-/

noncomputable section

open Function Set Submodule Module LieAlgebra LieModule
open scoped Classical

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

section Base

variable {I M N : Type*} [Finite I] [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [Module ℝ M] [IsScalarTower ℝ ℂ M] [Module ℝ N] [IsScalarTower ℝ ℂ N]
  (P : RootPairing I ℂ M N) [P.IsCrystallographic] [P.IsRootSystem]

-- The dimension argument extends Mathlib's RootPairing.linearIndepOn_root_baseOf
-- from a rational-valued functional to a real linear functional.
set_option backward.isDefEq.respectTransparency.types false in
private theorem complex_linearIndepOn_baseOf (f : Dual ℝ M) (hf : ∀ i, f (P.root i) ≠ 0) :
    LinearIndepOn ℂ P.root (IsAddIndecomposable.baseOf P.root (f : M →+ ℝ)) := by
  let := P.indexNeg
  let S := IsAddIndecomposable.baseOf P.root (f : M →+ ℝ)
  let _ : Fintype S := Fintype.ofFinite S
  let v (i : S) : P.rootSpan ℝ := P.rootSpanMem ℝ i
  have := RootPairing.IsValuedIn.trans P ℝ ℤ
  change LinearIndependent ℂ ((P.rootSpan ℝ).subtype ∘ v)
  have hs : span ℝ (range v) = ⊤ := by
    suffices span ℝ (range v) = span ℝ (range (P.rootSpanMem ℝ)) by
      rw [this, eq_top_iff, ← (P.rootSpan ℝ).subtype.map_le_map_iff' (by simp), map_span,
        ← image_univ, ← image_comp]
      simp
    apply le_antisymm (span_mono fun x i ↦ by aesop) (span_le.mpr ?_)
    rintro - ⟨i, rfl⟩
    suffices (P.rootSpanMem ℝ i : M) ∈ span ℝ (P.root '' S) by
      rw [← (injective_subtype (P.rootSpan ℝ)).mem_set_image, ← map_coe, SetLike.mem_coe, map_span,
        ← image_univ, ← image_comp]
      convert! this
      aesop
    rw [← span_span_of_tower ℤ, ← Submodule.coe_toAddSubgroup, span_int_eq_addSubgroupClosure,
      AddSubgroup.closure_image_isAddIndecomposable_baseOf P.root (by simp) (f : M →+ ℝ)
        (by simpa)]
    exact subset_span (AddSubgroup.subset_closure (by simp))
  have hc : Nat.card S = finrank ℂ M := by
    have hi : LinearIndependent ℝ v :=
      .of_comp (P.rootSpan ℝ).subtype (P.linearIndepOn_root_baseOf' f hf)
    let b : Basis S ℝ (P.rootSpan ℝ) := Basis.mk hi (by rw [hs])
    rw [← RootPairing.finrank_rootSpanIn ℝ P, finrank_eq_nat_card_basis b]
  have ht : span ℂ (range ((P.rootSpan ℝ).subtype ∘ v)) = ⊤ := by
    rw [range_comp, ← span_span_of_tower ℝ, span_image, hs]
    simp
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ht, finrank_top, ← hc,
    Fintype.card_eq_nat_card]

set_option backward.isDefEq.respectTransparency false in
omit [Finite I] [IsScalarTower ℝ ℂ M] [Module ℝ N] [IsScalarTower ℝ ℂ N]
  [P.IsCrystallographic] [P.IsRootSystem] in
private theorem complex_base_pos_iff (b : P.Base) (f : Dual ℝ M)
    (hf : ∀ j ∈ b.support, 0 < f (P.root j)) (i : I) :
    b.IsPos i ↔ 0 < f (P.root i) := by
  have hsum (g : I → ℤ) (hg : 0 < g) (hs : g.support ⊆ b.support) :
      0 < (∑ j ∈ b.support, g j) ∧ 0 < ∑ j ∈ b.support, (g j : ℝ) * f (P.root j) := by
    have hex : ∃ j, 0 < g j := by
      by_contra! h
      exact (not_le_of_gt hg) h
    obtain ⟨j, hj⟩ := hex
    have hm := hs (by simpa only [Function.mem_support] using ne_of_gt hj)
    refine ⟨Finset.sum_pos' (fun k _ ↦ hg.le k) ⟨j, hm, hj⟩, ?_⟩
    apply Finset.sum_pos'
    · intro k hk
      exact mul_nonneg (by exact_mod_cast hg.le k) (hf k hk).le
    · exact ⟨j, hm, mul_pos (by exact_mod_cast hj) (hf j hm)⟩
  obtain ⟨g, hgs, hg, he⟩ := b.exists_root_eq_sum_int i
  have hh : b.height i = ∑ j ∈ b.support, g j := b.height_eq_sum he
  have he' : f (P.root i) = ∑ j ∈ b.support, (g j : ℝ) * f (P.root j) := by
    rw [he]
    simp only [map_sum, map_zsmul, zsmul_eq_mul]
  rcases hg with hg | hg
  · exact iff_of_true (by rw [b.isPos_iff, hh]; exact (hsum g hg hgs).1)
      (he'.symm ▸ (hsum g hg hgs).2)
  · have h := hsum (-g) (neg_pos.mpr hg) (by simpa only [Function.support_neg] using hgs)
    have hn : b.height i < 0 := by
      simpa only [Pi.neg_apply, Finset.sum_neg_distrib, ← hh, neg_pos] using h.1
    have hfn : f (P.root i) < 0 := by
      simpa only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, ← he', neg_pos]
        using h.2
    exact iff_of_false (by rw [b.isPos_iff]; exact not_lt_of_ge hn.le) (not_lt_of_ge hfn.le)

/-- A regular real linear functional on the complex weight space
determines the root base and its positive system.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem exists_complex_rootBase_of_real_functional [P.IsReduced]
    (f : Dual ℝ M) (hf : ∀ i, f (P.root i) ≠ 0) :
    ∃ b : P.Base,
      (b.support : Set I) = IsAddIndecomposable.baseOf P.root (f : M →+ ℝ) ∧
      ∀ i, b.IsPos i ↔ 0 < f (P.root i) := by
  let := P.indexNeg
  let S := IsAddIndecomposable.baseOf P.root (f : M →+ ℝ)
  have hsp (i : I) : P.root i ∈ AddSubmonoid.closure (P.root '' S) ∨
      -P.root i ∈ AddSubmonoid.closure (P.root '' S) :=
    IsAddIndecomposable.mem_or_neg_mem_closure_baseOf P.root (f : M →+ ℝ) i (hf i) (by simp)
  let b := RootPairing.Base.mk' P S (complex_linearIndepOn_baseOf P f hf) hsp
  have hb : (b.support : Set I) = S := by simp [b, RootPairing.Base.mk']
  refine ⟨b, hb, complex_base_pos_iff P b f (fun j hj ↦ ?_)⟩
  have hj' : j ∈ S := hb ▸ hj
  exact hj'.1

end Base

section HalfSum

variable {I M N : Type*} [Fintype I] [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N]
  (P : RootPairing I ℂ M N) [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

set_option backward.isDefEq.respectTransparency false in
private theorem complex_simple_coroot_halfSum (i : I) (hi : i ∈ b.support) :
    P.coroot' i ((1 / 2 : ℂ) • ∑ j ∈ Finset.univ.filter b.IsPos, P.root j) = 1 := by
  let S := Finset.univ.filter b.IsPos
  let U := S.erase i
  have his : i ∈ S := by simpa [S] using b.isPos_of_mem_support hi
  have hnegative : ¬ b.IsPos (P.reflectionPerm i i) := by
    let := P.indexNeg
    change ¬ 0 < b.height (-i)
    rw [b.height_reflectionPerm_self, b.height_one_of_mem_support hi]
    norm_num
  have hmaps (j : I) (hj : j ∈ U) : P.reflectionPerm i j ∈ U := by
    obtain ⟨hji, hjS⟩ := Finset.mem_erase.mp hj
    have hjpos : b.IsPos j := (Finset.mem_filter.mp hjS).2
    have hpos := hjpos.reflectionPerm hi hji
    have hne : P.reflectionPerm i j ≠ i := by
      intro he
      have h' : j = P.reflectionPerm i i :=
        (P.reflectionPerm_self i j).symm.trans (congrArg (P.reflectionPerm i) he)
      exact hnegative (h' ▸ hjpos)
    exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩⟩
  have himage : U.image (P.reflectionPerm i) = U := by
    ext j
    constructor
    · rintro hj
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
      exact hmaps k hk
    · intro hj
      exact Finset.mem_image.mpr ⟨P.reflectionPerm i j, hmaps j hj, P.reflectionPerm_self i j⟩
  have hsum : ∑ j ∈ U, P.reflection i (P.root j) = ∑ j ∈ U, P.root j := by
    calc
      _ = ∑ j ∈ U, P.root (P.reflectionPerm i j) := by simp only [P.root_reflectionPerm]
      _ = ∑ j ∈ U.image (P.reflectionPerm i), P.root j :=
        (Finset.sum_image (P.reflectionPerm i).injective.injOn).symm
      _ = _ := by rw [himage]
  have hsplit : (∑ j ∈ S, P.root j) = P.root i + ∑ j ∈ U, P.root j := by
    have hS : S = insert i U := (Finset.insert_erase his).symm
    rw [hS, Finset.sum_insert (by simp [U])]
  let ρ := (1 / 2 : ℂ) • ∑ j ∈ S, P.root j
  have hr : P.reflection i ρ = ρ - P.root i := by
    dsimp only [ρ]
    rw [map_smul, hsplit, map_add, P.reflection_apply_self, map_sum, hsum]
    module
  rw [P.reflection_apply] at hr
  have hs : P.coroot' i ρ • P.root i = (1 : ℂ) • P.root i := by
    rw [one_smul]
    exact sub_right_inj.mp hr
  exact smul_left_injective ℂ (P.ne_zero i) hs

end HalfSum

set_option backward.isDefEq.respectTransparency false in
/-- The sum of the positive coroots evaluates to two on every simple
root and to a nonnegative integer on every dominant integral weight.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem exists_cartan_element_for_dominant_integral_height
    {g : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g] [IsKilling ℂ g]
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]
    (b : (IsKilling.rootSystem h).Base) :
    ∃ T : h, (∀ i : b.support, i.1.1 T = 2) ∧
      ∀ χ : Module.Dual ℂ h, (∀ i : b.support, ∃ m : ℕ, χ (IsKilling.coroot i.1.1) = (m : ℂ)) →
        ∃ n : ℕ, χ T = (n : ℂ) := by
  classical
  let P := IsKilling.rootSystem h
  let Q := P.flip
  let c := b.flip
  let T : h := ∑ j ∈ Finset.univ.filter c.IsPos, Q.root j
  refine ⟨T, ?_, ?_⟩
  · intro i
    have he := complex_simple_coroot_halfSum Q c i.1 i.property
    change (i.1.1 : Module.Dual ℂ h) ((1 / 2 : ℂ) • T) = 1 at he
    rw [map_smul, smul_eq_mul] at he
    change (i.1.1 : Module.Dual ℂ h) T = 2
    linear_combination 2 * he
  · intro χ hχ
    have hroot (i : h.root) (hi : c.IsPos i) : ∃ n : ℕ, χ (Q.root i) = (n : ℂ) := by
      apply hi.induction_on_add
      · intro j hj
        exact hχ ⟨j, hj⟩
      · intro j k l he hj hk
        obtain ⟨a, ha⟩ := hj
        obtain ⟨d, hd⟩ := hχ ⟨k, hk⟩
        exact ⟨a + d, by rw [he, map_add, ha, show χ (Q.root k) = (d : ℂ) from hd, Nat.cast_add]⟩
    have hsum (s : Finset h.root) (hs : ∀ i ∈ s, c.IsPos i) :
        ∃ n : ℕ, χ (∑ i ∈ s, Q.root i) = (n : ℂ) := by
      induction s using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | @insert i s hi ih =>
        obtain ⟨a, ha⟩ := hroot i (hs i (Finset.mem_insert_self i s))
        obtain ⟨d, hd⟩ := ih (fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
        exact ⟨a + d, by rw [Finset.sum_insert hi, map_add, ha, hd, Nat.cast_add]⟩
    exact hsum _ (fun i hi ↦ (Finset.mem_filter.mp hi).2)

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1050000 in
/-- The contravariant Weyl action sends the regular Cartan element to
an element of its opposite chamber, and transposes the weight action.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem exists_complexCartan_weyl_opposite
    (H : h) (hreg : ∀ α : h.root, (α.1 H).re ≠ 0) :
    let P := IsKilling.rootSystem h
    ∃ w : P.weylGroup,
      (∀ ξ : Module.Dual ℂ h,
        (RootPairing.Equiv.weightHom P w.1 ξ) H =
          ξ (RootPairing.Equiv.coweightEquiv P P w.1 H)) ∧
      ∀ α : h.root, (α.1 H).re < 0 →
        0 < (α.1 (RootPairing.Equiv.coweightEquiv P P w.1 H)).re := by
  intro P
  let f : Module.Dual ℝ (Module.Dual ℂ h) :=
    Complex.reLm.comp ((Module.Dual.eval ℂ h H).restrictScalars ℝ)
  have hf (i : h.root) : f (P.root i) = (i.1 H).re := rfl
  have hregular (i : h.root) : f (P.root i) ≠ 0 := (hf i).symm ▸ hreg i
  obtain ⟨b, _, hpos⟩ := exists_complex_rootBase_of_real_functional P f hregular
  obtain ⟨w, hw⟩ := exists_weylGroup_negative_on_positive P b f.toAddMonoidHom hregular
  let H' := RootPairing.Equiv.coweightEquiv P P w.1 H
  have he (ξ : Module.Dual ℂ h) :
      (RootPairing.Equiv.weightHom P w.1 ξ) H = ξ H' :=
    DFunLike.congr_fun (RootPairing.Hom.weight_coweight_transpose_apply P P H w.1.toHom) ξ
  have hflip (i : h.root) (hi : 0 < (i.1 H).re) : (i.1 H').re < 0 := by
    have h := hw i ((hpos i).mpr ((hf i).symm ▸ hi))
    change ((RootPairing.Equiv.weightHom P w.1 (P.root i)) H).re < 0 at h
    rw [he] at h
    exact h
  refine ⟨w, he, fun α ha ↦ ?_⟩
  let := P.indexNeg
  have hn : 0 < ((-α).1 H).re := by
    change 0 < (P.root (P.reflectionPerm α α) H).re
    rw [P.root_reflectionPerm, P.reflection_apply_self, LinearMap.neg_apply, Complex.neg_re]
    exact neg_pos.mpr ha
  have h := hflip (-α) hn
  change (P.root (P.reflectionPerm α α) H').re < 0 at h
  rw [P.root_reflectionPerm, P.reflection_apply_self, LinearMap.neg_apply, Complex.neg_re] at h
  exact neg_lt_zero.mp h

private def cartanCharacter (ν : Dual ℂ h) : h →ₗ⁅ℂ⁆ ℂ :=
  { ν with
    map_lie' := by
      intro X Y
      change ν ⁅X, Y⁆ = ⁅ν X, ν Y⁆
      rw [LieModule.IsTrivial.trivial, map_zero]
      change 0 = ν X * ν Y - ν Y * ν X
      exact (sub_eq_zero.mpr (mul_comm _ _)).symm }

/-- Opposite Harish–Chandra evaluations at shifted Cartan characters agree
when their normalized parameters lie in the same Weyl orbit. -/
theorem opposite_harishChandra_evaluation_eq_of_weyl
    (H : h) (hreg : ∀ α : h.root, (α.1 H).re ≠ 0)
    (pHC : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g) →ₐ[ℂ]
      UniversalEnvelopingAlgebra ℂ h)
    (hpHC : ∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g),
      (z : UniversalEnvelopingAlgebra ℂ g) -
        TauCeti.UniversalEnvelopingAlgebra.map ℂ h.incl (pHC z) ∈
          Submodule.span ℂ {a : UniversalEnvelopingAlgebra ℂ g |
            ∃ (X : positiveRootSubalgebra h H) (v : UniversalEnvelopingAlgebra ℂ g),
              a = UniversalEnvelopingAlgebra.ι ℂ (X : g) * v}) :
    let P := IsKilling.rootSystem h
    let ρ : Dual ℂ h := (1 / 2 : ℂ) • ∑ α ∈ Finset.univ.filter
      (fun α : h.root ↦ 0 < (α.1 H).re), P.root α
    ∀ (w : P.weylGroup) (χ ψ : h →ₗ⁅ℂ⁆ ℂ),
      ψ.toLinearMap = w.1.weightEquiv P P (χ.toLinearMap - ρ) + ρ →
      (UniversalEnvelopingAlgebra.lift ℂ χ).comp pHC =
        (UniversalEnvelopingAlgebra.lift ℂ ψ).comp pHC := by
  intro P ρ
  let f : Dual ℝ (Dual ℂ h) :=
    Complex.reLm.comp ((Module.Dual.eval ℂ h H).restrictScalars ℝ)
  have hf (i : h.root) : f (P.root i) = (i.1 H).re := rfl
  obtain ⟨b, hb, hpos⟩ := exists_complex_rootBase_of_real_functional P f (fun i ↦ (hf i).symm ▸ hreg i)
  have hρ : ρ = (1 / 2 : ℂ) • ∑ i ∈ Finset.univ.filter b.IsPos, P.root i := by
    have he : Finset.univ.filter b.IsPos = Finset.univ.filter (fun i : h.root ↦ 0 < (i.1 H).re) := by
      ext i
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, hf] using hpos i
    exact congrArg (fun s : Finset h.root ↦ (1 / 2 : ℂ) • ∑ i ∈ s, P.root i) he.symm
  let E (ν : Dual ℂ h) := (UniversalEnvelopingAlgebra.lift ℂ (cartanCharacter h (ν + ρ))).comp pHC
  have hs (i : b.support) (ν : Dual ℂ h) :
      E ν = E ((RootPairing.weylGroup.ofIdx P (i : h.root)).1.weightEquiv P P ν) := by
    have hi : (i : h.root) ∈ IsAddIndecomposable.baseOf P.root (f : Dual ℂ h →+ ℝ) :=
      hb ▸ i.property
    have hip : 0 < (i.1.1 H).re :=
      hf (i : h.root) ▸ (show 0 < f (P.root (i : h.root)) from hi.1)
    have hind (j k : h.root) (hj : 0 < (j.1 H).re) (hk : 0 < (k.1 H).re) :
        (i.1.1 : Dual ℂ h) ≠ (j.1 : Dual ℂ h) + (k.1 : Dual ℂ h) := by
      intro he
      have hj' : 0 < f (P.root j) := (hf j).symm ▸ hj
      have hk' : 0 < f (P.root k) := (hf k).symm ▸ hk
      exact (hi.2 j hj' k hk' he).elim (P.ne_zero j) (P.ne_zero k)
    have hc := complex_simple_coroot_halfSum P b (i : h.root) i.property
    rw [← hρ] at hc
    have hc' : ρ (IsKilling.coroot i.1.1) = 1 := hc
    apply opposite_harishChandra_evaluation_eq_of_simple_reflection h H hreg i hip hind
      pHC hpHC
    intro T
    change ((RootPairing.Equiv.reflection P (i : h.root)).weightEquiv P P ν + ρ) T =
      (ν + ρ) T + (1 - (ν + ρ) (IsKilling.coroot i.1.1)) * i.1.1 T
    rw [RootPairing.Equiv.reflection_weightEquiv]
    rw [P.reflection_apply]
    change ν T - ν (IsKilling.coroot i.1.1) * i.1.1 T + ρ T =
      ν T + ρ T + (1 - (ν (IsKilling.coroot i.1.1) + ρ (IsKilling.coroot i.1.1))) * i.1.1 T
    rw [hc']
    ring
  have hw (w : P.weylGroup) (ν : Dual ℂ h) : E ν = E (w.1.weightEquiv P P ν) := by
    obtain ⟨l, rfl⟩ := TauCeti.exists_wordProd_eq P b w
    induction l generalizing ν with
    | nil => simp
    | cons i l ih =>
        rw [TauCeti.wordProd_cons]
        change E ν = E (RootPairing.Equiv.weightHom P ((RootPairing.weylGroup.ofIdx P (i : h.root)).1 *
          (TauCeti.wordProd P b l).1) ν)
        rw [map_mul]
        exact (ih ν).trans (hs i _)
  intro w χ ψ hψ
  let ν : Dual ℂ h := χ.toLinearMap - ρ
  have hχ : cartanCharacter h (ν + ρ) = χ := by
    ext T
    change (ν + ρ) T = χ T
    rw [show ν + ρ = χ.toLinearMap from sub_add_cancel _ _]
    rfl
  have hψ' : cartanCharacter h (w.1.weightEquiv P P ν + ρ) = ψ := by
    ext T
    change (w.1.weightEquiv P P ν + ρ) T = ψ T
    rw [← hψ]
    rfl
  simpa only [E, hχ, hψ'] using hw w ν

end Langlands.RealCoveringGroups
