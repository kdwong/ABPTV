import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.WallProduct
import Mathlib.Algebra.Module.Submodule.Union

/-! # Restriction of a product to an individual wall -/

noncomputable section

open Langlands.RealCoveringGroups Module Representation

namespace Langlands.HarishChandra

variable {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω]
local notation "𝓟" => Algebra.adjoin ℂ (Set.range (fun b : Dual ℂ Ω ↦ (b : Ω → ℂ)))
local notation "𝓛" => Algebra.adjoin ℂ (Set.range (fun b : Dual ℂ ℂ ↦ (b : ℂ → ℂ)))

variable {ι K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  {G : ComplexAffineGroup K} {ρ : Representation ℂ K V}
  {α : ι → Dual ℂ Ω} {x w : Ω} {I J : Finset ι}
  {A B : Ω → ρ.IntertwiningMap ρ}

/-- There is a direction on the given hyperplane transverse to all others.

Blueprint: harish_chandra.transverse_wall
-/
theorem transverse_wall [Finite ι] (ha : Function.Injective α) (hw : ∀ i, α i w = 1)
    (i : ι) : ∃ y, α i y = 0 ∧ ∀ j, j ≠ i → α j y ≠ 0 := by
  have h (j : {j // j ≠ i}) : ∃ z, (α j.val - α i) z ≠ 0 := by
    by_contra! hn
    exact j.property (ha (LinearMap.ext fun z ↦ sub_eq_zero.mp (hn z)))
  obtain ⟨z,hz⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun j : {j // j ≠ i} ↦ α j.val - α i) h
  refine ⟨z - α i z • w,?_,fun j hj ↦ ?_⟩
  · rw [map_sub,map_smul,hw,smul_eq_mul,mul_one,sub_self]
  · rw [map_sub,map_smul,hw,smul_eq_mul,mul_one]
    exact hz ⟨j,hj⟩

/-- On a generic line in one wall all other factors are bijective
off a countable subset. The whole product is then nonzero.

Blueprint: harish_chandra.transverse_wall
-/
theorem IsWallProduct.transverse (h : IsWallProduct α x I A)
    (i : ι) {y : Ω} (hi : α i y = 0) (hy : ∀ j, j ≠ i → α j y ≠ 0) :
    ∃ D : Set ℂ, Dᶜ.Countable ∧ ∀ t ∈ D,
      (i ∈ I → A (x + t • y) ≠ 0) ∧ (i ∉ I → Function.Bijective (A (x + t • y))) := by
  induction h with
  | identity =>
    exact ⟨Set.univ,by simp,fun _ _ ↦ ⟨fun h ↦ (Finset.notMem_empty _ h).elim,
      fun _ ↦ Function.bijective_id⟩⟩
  | single j F D hd _ hn hb =>
    by_cases h : j = i
    · subst j
      refine ⟨Set.univ,by simp,fun t _ ↦ ⟨fun _ ↦ ?_,fun h ↦ (h (by simp)).elim⟩⟩
      simpa only [Function.comp_apply,map_add,map_smul,hi,smul_zero,add_zero] using hn
    let a := fun t : ℂ ↦ α j (x + t • y)
    have ha : Function.Injective a := by
      intro s t he
      simp only [a,map_add,map_smul,smul_eq_mul,add_right_inj] at he
      exact mul_right_cancel₀ (hy j h) he
    exact ⟨a ⁻¹' D,hd.preimage ha,fun _ ht ↦
      ⟨fun hm ↦ (h (Finset.mem_singleton.mp hm).symm).elim,fun _ ↦ hb _ ht⟩⟩
  | @comp _ I J A B _ _ hd h₁ h₂ =>
    obtain ⟨S,hS,hA⟩ := h₁
    obtain ⟨T,hT,hB⟩ := h₂
    refine ⟨S ∩ T,by rw [Set.compl_inter]; exact hS.union hT,fun t ht ↦ ?_⟩
    obtain ⟨hp,hb⟩ := hA t ht.1
    obtain ⟨hq,hc⟩ := hB t ht.2
    constructor
    · intro hu hz
      rcases Finset.mem_union.mp hu with h | h
      · have hj : i ∉ J := Finset.disjoint_left.mp hd h
        apply hp h
        refine DFunLike.ext _ _ fun v ↦ (hc hj).1 ?_
        exact (DFunLike.congr_fun hz v).trans (map_zero _).symm
      · have hj : i ∉ I := fun hh ↦ Finset.disjoint_left.mp hd hh h
        apply hq h
        refine DFunLike.ext _ _ fun v ↦ ?_
        obtain ⟨u,rfl⟩ := (hb hj).2 v
        exact DFunLike.congr_fun hz u
    · intro hu
      exact (hc fun h ↦ hu (Finset.mem_union_right _ h)).comp
        (hb fun h ↦ hu (Finset.mem_union_left _ h))

end Langlands.HarishChandra
