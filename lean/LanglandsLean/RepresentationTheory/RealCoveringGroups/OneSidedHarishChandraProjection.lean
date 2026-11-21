import LanglandsLean.RepresentationTheory.RealCoveringGroups.HarishChandraProjection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose

/-!
# The one-sided Harish-Chandra congruence

A central element has no negative-only PBW monomial. Its difference from
its opposite Cartan projection is therefore in the positive-left subspace.
A linear evaluation of prescribed Cartan weight evaluates this representative
by the ordinary enveloping character when positive generators vanish.

Home node: `unitary_shimura.infinitesimal_character`.
-/

noncomputable section

open LieAlgebra LieModule
open TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem commutator_mul_eigen
    {A : Type*} [Ring A] [Algebra ℂ A]
    (H x y : A) (a b : ℂ) (hx : ⁅H, x⁆ = a • x) (hy : ⁅H, y⁆ = b • y) :
    ⁅H, x * y⁆ = (a + b) • (x * y) := by
  have hmul : ⁅H, x * y⁆ = ⁅H, x⁆ * y + x * ⁅H, y⁆ := by
    simp only [Ring.lie_def]
    noncomm_ring
  rw [hmul, hx, hy, smul_mul_assoc, mul_smul_comm, add_smul]

private theorem pbwMonomial_lie_eigen
    {g I : Type*} [LieRing g] [LieAlgebra ℂ g]
    (H : g) (e : I → g) (a : I → ℂ)
    (he : ∀ i, ⁅H, e i⁆ = a i • e i) (word : List I) :
    ⁅UniversalEnvelopingAlgebra.ι ℂ H, pbwMonomial ℂ g e word⁆ =
      (word.map a).sum • pbwMonomial ℂ g e word := by
  induction word with
  | nil => simp [pbwMonomial_nil, Ring.lie_def]
  | cons i word ih =>
      rw [pbwMonomial_cons, List.map_cons, List.sum_cons]
      apply commutator_mul_eigen
      · rw [← (UniversalEnvelopingAlgebra.ι ℂ).map_lie, he, map_smul]
      · exact ih

private theorem basis_coordinate_zero_of_commute
    {A I : Type*} [Ring A] [Algebra ℂ A]
    (b : Module.Basis I ℂ A) (H : A) (a : I → ℂ)
    (hb : ∀ i, ⁅H, b i⁆ = a i • b i)
    (z : A) (hz : Commute H z) (i : I) (hi : a i ≠ 0) :
    b.repr z i = 0 := by
  classical
  let D : A →ₗ[ℂ] A := LieAlgebra.ad ℂ A H
  have heq : (b.coord i).comp D = a i • b.coord i := by
    apply b.ext
    intro j
    change b.repr ⁅H, b j⁆ i = a i • b.repr (b j) i
    rw [hb, map_smul]
    by_cases hij : j = i
    · subst j
      rfl
    · simp [Module.Basis.repr_self, Ne.symm hij]
  have he := LinearMap.congr_fun heq z
  change b.repr ⁅H, z⁆ i = a i * b.repr z i at he
  have hz0 : ⁅H, z⁆ = 0 := sub_eq_zero.mpr hz.eq
  rw [hz0, map_zero, Finsupp.zero_apply] at he
  exact (mul_eq_zero.mp he.symm).resolve_left hi

private theorem root_vectors_span_subalgebra
    {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    (h C : LieSubalgebra ℂ g) [LieRing.IsNilpotent h]
    (s : Set (Module.Dual ℂ h))
    (hC : C.toSubmodule =
      ⨆ a : Module.Dual ℂ h, ⨆ (_ : a ∈ s), (rootSpace h (a : h → ℂ)).toSubmodule) :
    ⊤ ≤ Submodule.span ℂ {x : C | ∃ a ∈ s, (x : g) ∈ rootSpace h (a : h → ℂ)} := by
  let T := Submodule.span ℂ {x : C | ∃ a ∈ s, (x : g) ∈ rootSpace h (a : h → ℂ)}
  have hle : C.toSubmodule ≤ T.map C.toSubmodule.subtype := by
    conv_lhs => rw [hC]
    refine iSup_le fun a ↦ iSup_le fun ha ↦ ?_
    intro x hx
    have hxC : x ∈ C := by
      change x ∈ C.toSubmodule
      rw [hC]
      have hinc : (rootSpace h (a : h → ℂ)).toSubmodule ≤
          ⨆ b : Module.Dual ℂ h, ⨆ (_ : b ∈ s),
            (rootSpace h (b : h → ℂ)).toSubmodule :=
        le_iSup_of_le a (le_iSup_of_le ha le_rfl)
      exact hinc hx
    exact ⟨⟨x, hxC⟩, Submodule.subset_span ⟨a, ha, hx⟩, rfl⟩
  intro x _
  obtain ⟨y, hy, he⟩ := hle x.property
  have hyx : y = x := Subtype.ext he
  exact hyx ▸ hy

private theorem real_list_sum_nonpos {I : Type*} (a : I → ℝ)
    (word : List I) (ha : ∀ i ∈ word, a i ≤ 0) : (word.map a).sum ≤ 0 := by
  induction word with
  | nil => simp
  | cons i word ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_nonpos (ha i (by simp)) (ih fun j hj ↦ ha j (by simp [hj]))

private theorem real_list_sum_zero_of_nonpos {I : Type*} (a : I → ℝ)
    (word : List I) (ha : ∀ i ∈ word, a i ≤ 0) (hs : (word.map a).sum = 0) :
    ∀ i ∈ word, a i = 0 := by
  induction word with
  | nil => simp
  | cons i word ih =>
      have hi : a i ≤ 0 := ha i (by simp)
      have ht : (word.map a).sum ≤ 0 :=
        real_list_sum_nonpos a word (fun j hj ↦ ha j (by simp [hj]))
      simp only [List.map_cons, List.sum_cons] at hs
      have he : a i = 0 := by linarith
      have htail : (word.map a).sum = 0 := by linarith
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact he
      · exact ih (fun j hj ↦ ha j (by simp [hj])) htail j hj

private theorem complex_re_list_sum {I : Type*} (a : I → ℂ) (word : List I) :
    ((word.map a).sum).re = (word.map fun i ↦ (a i).re).sum := by
  induction word with
  | nil => simp
  | cons i word ih => simp only [List.map_cons, List.sum_cons, Complex.add_re, ih]

private theorem pbwMonomial_mem_enveloping_range
    {g I : Type*} [LieRing g] [LieAlgebra ℂ g]
    (h : LieSubalgebra ℂ g) (e : I → g) (word : List I)
    (he : ∀ i ∈ word, e i ∈ h) :
    pbwMonomial ℂ g e word ∈ (UniversalEnvelopingAlgebra.lift ℂ
      ((UniversalEnvelopingAlgebra.ι ℂ).comp h.incl)).range := by
  induction word with
  | nil => rw [pbwMonomial_nil]; exact Subalgebra.one_mem _
  | cons i word ih =>
      rw [pbwMonomial_cons]
      apply Subalgebra.mul_mem
      · refine ⟨UniversalEnvelopingAlgebra.ι ℂ (⟨e i, he i (by simp)⟩ : h), ?_⟩
        change UniversalEnvelopingAlgebra.lift ℂ
          ((UniversalEnvelopingAlgebra.ι ℂ).comp h.incl)
            (UniversalEnvelopingAlgebra.ι ℂ (⟨e i, he i (by simp)⟩ : h)) = _
        rw [UniversalEnvelopingAlgebra.lift_ι_apply]
        rfl
      · exact ih fun j hj ↦ he j (by simp [hj])

private theorem central_mem_cartan_sup_positive_of_weighted_bases
    {g I J : Type*} [LieRing g] [LieAlgebra ℂ g] [LinearOrder I] [LinearOrder J]
    (p C h : LieSubalgebra ℂ g) (hc : IsCompl p.toSubmodule C.toSubmodule)
    (bp : Module.Basis I ℂ p) (bc : Module.Basis J ℂ C)
    (H : g) (ap : I → ℂ) (ac : J → ℂ)
    (hp : ∀ i, ⁅H, (bp i : g)⁆ = ap i • (bp i : g))
    (hC : ∀ j, ⁅H, (bc j : g)⁆ = ac j • (bc j : g))
    (hCre : ∀ j, (ac j).re ≤ 0)
    (hCzero : ∀ j, (ac j).re = 0 → (bc j : g) ∈ h)
    (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g)) :
    let i := UniversalEnvelopingAlgebra.lift ℂ
      ((UniversalEnvelopingAlgebra.ι ℂ).comp h.incl)
    let P := Submodule.span ℂ {u : UniversalEnvelopingAlgebra ℂ g |
      ∃ (X : p) (v : UniversalEnvelopingAlgebra ℂ g),
        u = UniversalEnvelopingAlgebra.ι ℂ (X : g) * v};
    (z : UniversalEnvelopingAlgebra ℂ g) ∈ i.toLinearMap.range ⊔ P := by
  classical
  dsimp only
  let B := LieSubalgebra.relativePBWBasis C hc bp bc
  let a (t : (I →₀ ℕ) × (J →₀ ℕ)) : ℂ :=
    ((t.1.toMultiset.sort (· ≤ ·)).map ap).sum +
      ((t.2.toMultiset.sort (· ≤ ·)).map ac).sum
  have hB (t) : ⁅UniversalEnvelopingAlgebra.ι ℂ H, B t⁆ = a t • B t := by
    rcases t with ⟨α, β⟩
    dsimp only [B, a]
    rw [LieSubalgebra.relativePBWBasis_apply, Module.Basis.pbwBasis_apply,
      map_pbwMonomial]
    exact commutator_mul_eigen _ _ _ _ _
      (pbwMonomial_lie_eigen H (fun i ↦ (bp i : g)) ap hp _)
      (pbwMonomial_lie_eigen H (fun j ↦ (bc j : g)) ac hC _)
  have hz : Commute (UniversalEnvelopingAlgebra.ι ℂ H) (z : UniversalEnvelopingAlgebra ℂ g) :=
    Subalgebra.mem_center_iff.mp z.property _
  rw [← B.linearCombination_repr (z : UniversalEnvelopingAlgebra ℂ g),
    Finsupp.linearCombination_apply, Finsupp.sum]
  apply Submodule.sum_mem
  intro t ht
  by_cases hcoef : B.repr (z : UniversalEnvelopingAlgebra ℂ g) t = 0
  · simp [hcoef]
  apply Submodule.smul_mem
  have hat : a t = 0 := by
    by_contra ha
    exact hcoef (basis_coordinate_zero_of_commute B _ a hB z hz t ha)
  rcases t with ⟨α, β⟩
  by_cases hα : α = 0
  · have hsum : (((β.toMultiset.sort (· ≤ ·)).map ac).sum).re = 0 := by
      simpa [a, hα, Finsupp.toMultiset_zero] using congrArg Complex.re hat
    have hall : ∀ j ∈ β.toMultiset.sort (· ≤ ·), (bc j : g) ∈ h := by
      intro j hj
      apply hCzero j
      exact real_list_sum_zero_of_nonpos (fun j ↦ (ac j).re) _
        (fun j _ ↦ hCre j) ((complex_re_list_sum ac _).symm.trans hsum) j hj
    apply Submodule.mem_sup_left
    dsimp only [B]
    rw [LieSubalgebra.relativePBWBasis_apply, hα, Finsupp.toMultiset_zero,
      Multiset.sort_zero, pbwMonomial_nil, one_mul,
      Module.Basis.pbwBasis_apply, map_pbwMonomial]
    exact pbwMonomial_mem_enveloping_range h _ _ hall
  · have hword : α.toMultiset.sort (· ≤ ·) ≠ [] := by
      intro he
      have hm : α.toMultiset = 0 := by
        simpa only [he, Multiset.coe_nil] using
          (Multiset.sort_eq α.toMultiset (· ≤ ·)).symm
      have hf := congrArg Multiset.toFinsupp hm
      exact hα (by simpa only [Finsupp.toMultiset_toFinsupp,
        Multiset.toFinsupp_zero] using hf)
    obtain ⟨j, word, hw⟩ := List.exists_cons_of_ne_nil hword
    apply Submodule.mem_sup_right
    apply Submodule.subset_span
    dsimp only [B]
    rw [LieSubalgebra.relativePBWBasis_apply, hw, pbwMonomial_cons, mul_assoc]
    exact ⟨bp j, _, rfl⟩

private theorem central_mem_cartan_sup_positive
    {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (H : h)
    (hreg : ∀ a : Module.Dual ℂ h, rootSpace h (a : h → ℂ) ≠ ⊥ →
      (a H).re = 0 → a = 0)
    (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ g)) :
    let i := UniversalEnvelopingAlgebra.lift ℂ
      ((UniversalEnvelopingAlgebra.ι ℂ).comp h.incl)
    let P := Submodule.span ℂ {u : UniversalEnvelopingAlgebra ℂ g |
      ∃ (X : positiveRootSubalgebra h H) (v : UniversalEnvelopingAlgebra ℂ g),
        u = UniversalEnvelopingAlgebra.ι ℂ (X : g) * v};
    (z : UniversalEnvelopingAlgebra ℂ g) ∈ i.toLinearMap.range ⊔ P := by
  classical
  let p := positiveRootSubalgebra h H
  let C := nonnegativeRootSubalgebra h (-H)
  let sp : Set p := {x | ∃ a : Module.Dual ℂ h,
    0 < (a H).re ∧ (x : g) ∈ rootSpace h (a : h → ℂ)}
  let sc : Set C := {x | ∃ a : Module.Dual ℂ h,
    (a H).re ≤ 0 ∧ (x : g) ∈ rootSpace h (a : h → ℂ)}
  have hsp : ⊤ ≤ Submodule.span ℂ sp :=
    root_vectors_span_subalgebra h p {a | 0 < (a H).re} (by
      simp only [p, positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule,
        Set.mem_ofPred_eq])
  have hsc : ⊤ ≤ Submodule.span ℂ sc :=
    root_vectors_span_subalgebra h C {a | (a H).re ≤ 0} (by
      simp only [C, nonnegativeRootSubalgebra, LieSubmodule.iSup_toSubmodule,
        Set.mem_ofPred_eq, map_neg, Complex.neg_re, neg_nonneg])
  let I := ↥((linearIndepOn_empty ℂ (id : p → p)).extend (Set.empty_subset sp))
  let J := ↥((linearIndepOn_empty ℂ (id : C → C)).extend (Set.empty_subset sc))
  let bp : Module.Basis I ℂ p := Module.Basis.ofSpan hsp
  let bc : Module.Basis J ℂ C := Module.Basis.ofSpan hsc
  have hbp (i : I) : ∃ a : Module.Dual ℂ h,
      0 < (a H).re ∧ (bp i : g) ∈ rootSpace h (a : h → ℂ) :=
    Module.Basis.ofSpan_subset hsp (Set.mem_range_self i)
  have hbc (j : J) : ∃ a : Module.Dual ℂ h,
      (a H).re ≤ 0 ∧ (bc j : g) ∈ rootSpace h (a : h → ℂ) :=
    Module.Basis.ofSpan_subset hsc (Set.mem_range_self j)
  choose ap hap hbp using hbp
  choose ac hac hbc using hbc
  let : LinearOrder I := IsWellOrder.linearOrder WellOrderingRel
  let : LinearOrder J := IsWellOrder.linearOrder WellOrderingRel
  have hp (i : I) : ⁅(H : g), (bp i : g)⁆ = ap i H • (bp i : g) :=
    LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace (hbp i) H
  have hC (j : J) : ⁅(H : g), (bc j : g)⁆ = ac j H • (bc j : g) :=
    LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace (hbc j) H
  have hCzero (j : J) (hj : (ac j H).re = 0) : (bc j : g) ∈ h := by
    have hn : rootSpace h (ac j : h → ℂ) ≠ ⊥ := by
      intro he
      have hz : (bc j : g) = 0 := by simpa [he] using hbc j
      exact bc.ne_zero j (Subtype.ext hz)
    have hz := hreg (ac j) hn hj
    have hx := hbc j
    rw [hz] at hx
    change (bc j : g) ∈ rootSpace h (0 : h → ℂ) at hx
    rw [rootSpace_zero_eq] at hx
    exact hx
  exact central_mem_cartan_sup_positive_of_weighted_bases p C h
    (isCompl_positive_nonpositive_rootSubalgebra h H) bp bc (H : g)
      (fun i ↦ ap i H) (fun j ↦ ac j H) hp hC hac hCzero z

private theorem positive_congruence_of_cartan_component
    {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (i : B →ₐ[ℂ] A) (P N : Submodule ℂ A) (z : A) (u : B)
    (hd : Disjoint i.toLinearMap.range (P ⊔ N))
    (hmem : z ∈ i.toLinearMap.range ⊔ P) (hproj : z - i u ∈ P ⊔ N) :
    z - i u ∈ P := by
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp hmem
  have hxJ : x - i u ∈ P ⊔ N := by
    have ht := (P ⊔ N).sub_mem hproj (Submodule.mem_sup_left hy)
    convert ht using 1
    rw [← hxy]
    abel
  have hx0 := Submodule.disjoint_def.mp hd (x - i u)
    (i.toLinearMap.range.sub_mem hx ⟨u, rfl⟩) hxJ
  have hxu : x = i u := sub_eq_zero.mp hx0
  have heq : z - i u = y := by rw [← hxy, hxu]; abel
  rw [heq]
  exact hy

/-- The opposite Harish-Chandra projection satisfies the stronger one-sided
congruence needed for evaluation on the original induced functions. -/
theorem existsUnique_opposite_harishChandra_projection_positive
    {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]
    (H : h) (hreg : ∀ α : h.root, (α.1 H).re ≠ 0) :
    let U := UniversalEnvelopingAlgebra ℂ g
    let Uh := UniversalEnvelopingAlgebra ℂ h
    let i : Uh →ₐ[ℂ] U := UniversalEnvelopingAlgebra.lift ℂ
      ((UniversalEnvelopingAlgebra.ι ℂ).comp h.incl)
    let nplus := positiveRootSubalgebra h H
    let positiveLeft := Submodule.span ℂ {u : U |
      ∃ (X : nplus) (v : U), u = UniversalEnvelopingAlgebra.ι ℂ (X : g) * v}
    ∃! p : Subalgebra.center ℂ U →ₐ[ℂ] Uh,
      ∀ z : Subalgebra.center ℂ U, (z : U) - i (p z) ∈ positiveLeft := by
  dsimp only
  let U := UniversalEnvelopingAlgebra ℂ g
  let Uh := UniversalEnvelopingAlgebra ℂ h
  let i : Uh →ₐ[ℂ] U := UniversalEnvelopingAlgebra.lift ℂ
    ((UniversalEnvelopingAlgebra.ι ℂ).comp h.incl)
  let nplus := positiveRootSubalgebra h H
  let nminus := positiveRootSubalgebra h (-H)
  let P := Submodule.span ℂ {u : U |
    ∃ (X : nplus) (v : U), u = UniversalEnvelopingAlgebra.ι ℂ (X : g) * v}
  let N := Submodule.span ℂ {u : U |
    ∃ (X : nminus) (v : U), u = v * UniversalEnvelopingAlgebra.ι ℂ (X : g)}
  change ∃! p : Subalgebra.center ℂ U →ₐ[ℂ] Uh,
    ∀ z : Subalgebra.center ℂ U, (z : U) - i (p z) ∈ P
  have hreg' : ∀ a : Module.Dual ℂ h, rootSpace h (a : h → ℂ) ≠ ⊥ →
      (a H).re = 0 → a = 0 := by
    intro a ha he
    by_contra hanz
    let α : Weight ℂ h g := ⟨a, ha⟩
    have hα : α.IsNonZero := fun hz ↦ hanz (DFunLike.coe_injective hz)
    let β : h.root := ⟨α, by simpa [LieSubalgebra.root] using hα⟩
    exact (hreg β) he
  have htri : IsCompl nplus.toSubmodule (h.toSubmodule ⊔ nminus.toSubmodule) :=
    isCompl_positive_cartan_sup_negative_rootSubalgebra h H hreg'
  have hhn : Disjoint h.toSubmodule nminus.toSubmodule :=
    disjoint_cartan_positive_rootSubalgebra h (-H)
  have hnormal : ∀ (Y : h) (X : nminus), ⁅(Y : g), (X : g)⁆ ∈ nminus := by
    intro Y X
    let S := ⨆ a : Module.Dual ℂ h, ⨆ (_ : 0 < (a (-H)).re), rootSpace h (a : h → ℂ)
    change ⁅Y, (X : g)⁆ ∈ S
    exact S.lie_mem X.property
  have hd : Disjoint i.toLinearMap.range (P ⊔ N) :=
    disjoint_enveloping_cartan_nilpotent_terms nplus h nminus htri hhn hnormal
  obtain ⟨p, hp, huniq⟩ := existsUnique_opposite_harishChandra_projection h H hreg
  refine ⟨p, ?_, ?_⟩
  · intro z
    exact positive_congruence_of_cartan_component i P N z (p z) hd
      (central_mem_cartan_sup_positive h H hreg' z) (hp z)
  · intro q hq
    apply huniq q
    intro z
    exact Submodule.mem_sup_left (hq z)

/-- A linear evaluation with the prescribed Cartan weight and positive-root
vanishing evaluates a one-sided Cartan representative by its ordinary character. -/
theorem enveloping_evaluation_of_positive_congruence
    {g V W : Type*} [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (h nplus : LieSubalgebra ℂ g) (d : g →ₗ⁅ℂ⁆ Module.End ℂ V)
    (F : V →ₗ[ℂ] W) («λ» : h →ₗ⁅ℂ⁆ ℂ)
    (hpositive : ∀ (X : nplus) v, F (d (X : g) v) = 0)
    (hcartan : ∀ (H : h) v, F (d (H : g) v) = «λ» H • F v)
    (z : UniversalEnvelopingAlgebra ℂ g) (u : UniversalEnvelopingAlgebra ℂ h)
    (hz : z - UniversalEnvelopingAlgebra.lift ℂ
        ((UniversalEnvelopingAlgebra.ι ℂ).comp h.incl) u ∈
      Submodule.span ℂ {a : UniversalEnvelopingAlgebra ℂ g |
        ∃ (X : nplus) (v : UniversalEnvelopingAlgebra ℂ g),
          a = UniversalEnvelopingAlgebra.ι ℂ (X : g) * v}) (v : V) :
    F (UniversalEnvelopingAlgebra.lift ℂ d z v) =
      UniversalEnvelopingAlgebra.lift ℂ «λ» u • F v := by
  let D := UniversalEnvelopingAlgebra.lift ℂ d
  let i := UniversalEnvelopingAlgebra.lift ℂ
    ((UniversalEnvelopingAlgebra.ι ℂ).comp h.incl)
  have hvalue (u : UniversalEnvelopingAlgebra ℂ h) (v : V) :
      F (D (i u) v) = UniversalEnvelopingAlgebra.lift ℂ «λ» u • F v := by
    induction u using induction_ι generalizing v with
    | ι H =>
        simpa only [i, D, UniversalEnvelopingAlgebra.lift_ι_apply,
          LieHom.comp_apply, LieSubalgebra.coe_incl] using hcartan H v
    | algebraMap r => simp [i, D, Algebra.algebraMap_eq_smul_one]
    | add a b ha hb =>
        simp only [map_add, LinearMap.add_apply, ha, hb, add_smul]
    | mul a b ha hb =>
        simp only [map_mul, Module.End.mul_apply, ha, hb, smul_smul]
  let L : UniversalEnvelopingAlgebra ℂ g →ₗ[ℂ] W :=
    { toFun := fun a ↦ F (D a v)
      map_add' := by intro a b; simp
      map_smul' := by intro r a; simp }
  have hkill : Submodule.span ℂ {a : UniversalEnvelopingAlgebra ℂ g |
      ∃ (X : nplus) (u : UniversalEnvelopingAlgebra ℂ g),
        a = UniversalEnvelopingAlgebra.ι ℂ (X : g) * u} ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨X, a, rfl⟩
    change F (D (UniversalEnvelopingAlgebra.ι ℂ (X : g) * a) v) = 0
    rw [map_mul, Module.End.mul_apply]
    change F (UniversalEnvelopingAlgebra.lift ℂ d
      (UniversalEnvelopingAlgebra.ι ℂ (X : g)) (D a v)) = 0
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    exact hpositive X (D a v)
  have he : L (z - i u) = 0 := hkill hz
  change F (D (z - i u) v) = 0 at he
  rw [map_sub, LinearMap.sub_apply, map_sub] at he
  exact (sub_eq_zero.mp he).trans (hvalue u v)


end Langlands.RealCoveringGroups
