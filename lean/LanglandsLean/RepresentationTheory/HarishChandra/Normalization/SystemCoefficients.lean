import LanglandsLean.RepresentationTheory.HarishChandra.Normalization.SystemRescaling

/-! # A single matrix coefficient determines every scalar correction -/

noncomputable section

open Langlands.RealCoveringGroups Module Representation

namespace Langlands.HarishChandra.IsStandardSystem

variable {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω]

variable {ι K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V}

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]
  {J₀ : Type*} {C : J₀ → Finset ι} {x w : Ω}
  {π : J₀ → Ω → g →ₗ⁅ℂ⁆ End ℂ V}
  {D : ∀ i j, Hom ρ (π i x) ρ (π j x)}
  (hd : IsStandardSystem ρ π C w x D)
  (s t : J₀) (hs : ∀ i, C s ⊆ C i) (ht : ∀ i, C i ⊆ C t)
  (B : ∀ i j, Hom ρ (π i x) ρ (π j x))
  (hb : ∀ i j, C i ⊆ C j → B i j ≠ 0 ∧ IsRegularAlong w x (π i) (π j) (B i j))

include hd hs ht hb

set_option maxHeartbeats 2000000 in
/-- A vector and functional detecting the long value give all the correcting
ratios. The constants indexing the corrected system are independent of both.

Blueprint: harish_chandra.system_coefficients
-/
theorem coefficient_normalization :
    ∃ c : J₀ → ℂ, (∀ i, c i ≠ 0) ∧ (∀ i, B s i = c i • D s i) ∧
    ∀ v (f : Dual ℂ V), f (B s t v) ≠ 0 →
      let m := fun j ↦ f (B j t (B s j v))
      let n := fun i j ↦ f (B j t (B i j (B s i v)))
      (∀ j, m j ≠ 0) ∧ (∀ i j, C i ⊆ C j → n i j ≠ 0) ∧
      (∀ i j, C i ⊆ C j → (m j / n i j) • B i j = (c j / c i) • D i j) ∧
      IsStandardSystem ρ π C w x (fun i j ↦ (m j / n i j) • B i j) := by
  have line (i j) (h : C i ⊆ C j) : ∃ a : ℂ, a ≠ 0 ∧ B i j = a • D i j := by
    obtain ⟨a,he,_⟩ := (hd.regular i j h).2.2 _ (hb i j h).2
    exact ⟨a,fun ha ↦ (hb i j h).1 (by rw [he,ha,zero_smul]),he⟩
  choose c hc he using fun i ↦ line s i (hs i)
  choose d hd₀ hd₁ using fun j ↦ line j t (ht j)
  refine ⟨c,hc,he,fun v f hf ↦ ?_⟩
  intro m n
  have hv : f (D s t v) ≠ 0 := by
    intro h
    apply hf
    rw [he]
    change f (c t • D s t v) = 0
    rw [map_smul,h,smul_zero]
  have hm (j) : m j = d j * (c j * f (D s t v)) := by
    dsimp only [m]
    rw [hd₁,he,hd.product s j t (hs j) (ht j)]
    change f (d j • D j t (c j • D s j v)) = d j * (c j * f (D j t (D s j v)))
    simp only [map_smul,smul_eq_mul]
  have hmul (i j) (h : C i ⊆ C j) : n i j ≠ 0 ∧
      (m j / n i j) • B i j = (c j / c i) • D i j := by
    obtain ⟨a,ha,ha'⟩ := line i j h
    have hn : n i j = d j * (a * (c i * f (D s t v))) := by
      dsimp only [n]
      rw [hd₁,ha',he,hd.product s j t (hs j) (ht j),hd.product s i j (hs i) h]
      change f (d j • D j t (a • D i j (c i • D s i v))) =
        d j * (a * (c i * f (D j t (D i j (D s i v)))))
      simp only [map_smul,smul_eq_mul]
    rw [hn,hm,ha',smul_smul]
    refine ⟨mul_ne_zero (hd₀ j) (mul_ne_zero ha (mul_ne_zero (hc i) hv)),?_⟩
    congr 1
    have hdj := hd₀ j
    have hci := hc i
    field_simp
  have h' := fun i j h ↦ (hmul i j h).2
  exact ⟨fun j ↦ by rw [hm]; exact mul_ne_zero (hd₀ j) (mul_ne_zero (hc j) hv),
    fun i j h ↦ (hmul i j h).1,h',hd.rescale c hc _ h'⟩

/-- The exact product law can be tested using just one coefficient on each
increasing interval, with the same vector and functional for all intervals.

Blueprint: harish_chandra.system_coefficients
-/
theorem coherent_iff (v : V) (f : Dual ℂ V) (hf : f (B s t v) ≠ 0) :
    IsStandardSystem ρ π C w x B ↔
      ∀ i j, C i ⊆ C j → f (B j t (B i j (B s i v))) = f (B j t (B s j v)) := by
  constructor
  · intro h i j hij
    rw [h.product s i j (hs i) hij]
    rfl
  intro he
  obtain ⟨c,hc,_,h⟩ := hd.coefficient_normalization s t hs ht B hb
  obtain ⟨hm,_,hv,_⟩ := h v f hf
  apply hd.rescale c hc B
  intro i j hij
  have eq := hv i j hij
  dsimp only at eq hm
  rw [he i j hij,div_self (hm j),one_smul] at eq
  exact eq

end Langlands.HarishChandra.IsStandardSystem
