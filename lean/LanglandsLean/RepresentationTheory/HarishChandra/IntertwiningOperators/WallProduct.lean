import LanglandsLean.RepresentationTheory.HarishChandra.Families.LinePullback
import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.OperatorValue

/-! # Products in distinct wall coordinates -/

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

/-- The empty product, single factors in one wall coordinate and
products over disjoint wall sets. No nonvanishing condition is imposed
on a composite at x.

Blueprint: harish_chandra.wall_product
-/
inductive IsWallProduct (α : ι → Dual ℂ Ω) (x : Ω) :
    Finset ι → (Ω → ρ.IntertwiningMap ρ) → Prop
  | identity : IsWallProduct α x ∅ (fun _ ↦ IntertwiningMap.id ρ)
  | single (i : ι) (F : ℂ → ρ.IntertwiningMap ρ) (D : Set ℂ) (hD : Dᶜ.Countable)
      (hF : HasOperatorValue 𝓛 D (α i x) F (F (α i x)))
      (hn : F (α i x) ≠ 0) (hi : ∀ t ∈ D, Function.Bijective (F t)) :
      IsWallProduct α x {i} (F ∘ α i)
  | comp [DecidableEq ι] {I J : Finset ι} {A B : Ω → ρ.IntertwiningMap ρ}
      (hA : IsWallProduct α x I A) (hB : IsWallProduct α x J B) (h : Disjoint I J) :
      IsWallProduct α x (I ∪ J) (fun z ↦ (B z).comp (A z))

/-- The inverse image of a co-countable set under a normalized coordinate.

Blueprint: harish_chandra.wall_product
-/
theorem generic_coordinate {L : Dual ℂ Ω} (hw : L w = 1) {D : Set ℂ} (hd : Dᶜ.Countable) :
    IsGenericAlong w (L ⁻¹' D) := by
  intro y
  have hi : Function.Injective (fun t : ℂ ↦ L (y + t • w)) := by
    intro s t he
    simpa only [map_add,map_smul,hw,smul_eq_mul,mul_one,add_right_inj] using he
  exact hd.preimage hi

/-- On a line through x a constant coordinate takes its allowed value.

Blueprint: harish_chandra.wall_product
-/
theorem radial_coordinate (L : Dual ℂ Ω) {D : Set ℂ} (hd : Dᶜ.Countable)
    (x y : Ω) : {t : ℂ | x + t • y ∉ L ⁻¹' insert (L x) D}.Countable := by
  by_cases h : L y = 0
  · simp [map_add,map_smul,h]
  have hi : Function.Injective (fun t : ℂ ↦ L (x + t • y)) := by
    intro s t he
    simp only [map_add,map_smul,smul_eq_mul,add_right_inj] at he
    exact mul_right_cancel₀ h he
  exact (hd.preimage hi).mono fun _ hz h' ↦ hz (Set.mem_insert_of_mem _ h')

set_option maxHeartbeats 750000 in
/-- Simultaneous regularity including along directions lying on a wall.

Blueprint: harish_chandra.wall_product
-/
theorem IsWallProduct.regular (h : IsWallProduct α x I A)
    (hG : G.IsReductive) (hr : G.IsRational ρ) (ha : G.FiniteMultiplicities ρ)
    (hw : ∀ i, α i w = 1) :
    ∃ U : Set Ω, IsGenericAlong w U ∧ (∀ y, {t : ℂ | x + t • y ∉ U}.Countable) ∧
      HasOperatorValue 𝓟 U x A (A x) := by
  induction h with
  | identity => exact ⟨Set.univ,fun _ ↦ by simp,fun _ ↦ by simp,HasOperatorValue.identity⟩
  | single i F D hD hF _ _ =>
    refine ⟨α i ⁻¹' insert (α i x) D,(generic_coordinate (hw i) hD).mono
      (Set.preimage_mono (Set.subset_insert _ _)),radial_coordinate _ hD x,fun v f ↦ ?_⟩
    obtain ⟨p,hp,q,hq,hn,he,hx⟩ := hF v f
    refine ⟨p ∘ α i,polynomial_pullback _ _ hp,q ∘ α i,polynomial_pullback _ _ hq,
      hn,fun z hz ↦ ?_,hx⟩
    change p (α i z) * f (F (α i z) v) = q (α i z)
    rcases (show α i z ∈ insert (α i x) D from hz) with he' | hz
    · rw [he']; exact hx
    · exact he _ hz
  | comp _ _ _ h₁ h₂ =>
    obtain ⟨S,hs,hS,hA⟩ := h₁
    obtain ⟨T,ht,hT,hB⟩ := h₂
    refine ⟨S ∩ T,hs.inter ht,fun y ↦ ?_,
      (hB.restrict Set.inter_subset_right).comp (hA.restrict Set.inter_subset_left) hG hr ha⟩
    exact ((hS y).union (hT y)).mono fun t hz ↦
      or_iff_not_imp_left.mpr fun h ↦ fun h' ↦ hz ⟨not_not.mp h,h'⟩

end Langlands.HarishChandra
