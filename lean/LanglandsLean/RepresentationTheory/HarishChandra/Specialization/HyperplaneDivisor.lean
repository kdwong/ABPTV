import LanglandsLean.RepresentationTheory.HarishChandra.Families.GenericAlong

/-! # Division by an affine linear form -/

noncomputable section

open Module

namespace Langlands.HarishChandra

variable {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω]
local notation "𝓟" => Algebra.adjoin ℂ (Set.range (fun b : Dual ℂ Ω ↦ (b : Ω → ℂ)))
local notation "𝓛" => Algebra.adjoin ℂ (Set.range (fun b : Dual ℂ ℂ ↦ (b : ℂ → ℂ)))

/-- The equation of a hyperplane generates its vanishing ideal.

Blueprint: harish_chandra.hyperplane_divisor
-/
theorem hyperplane_divisor {L : Dual ℂ Ω} {w x : Ω} (hw : L w = 1)
    {f : Ω → ℂ} (hf : f ∈ 𝓟) (hz : ∀ y, L y = L x → f y = 0) :
    ∃ q ∈ 𝓟, ∀ y, f y = (L y - L x) * q y := by
  let d := fun y ↦ L y - L x
  have hd : d ∈ 𝓟 :=
    (𝓟).sub_mem (Algebra.subset_adjoin ⟨L,rfl⟩) ((𝓟).algebraMap_mem (L x))
  let π := fun y ↦ y - d y • w
  have he (y) : L (π y) = L x := by
    simp only [π,d,map_sub,map_smul,smul_eq_mul,hw,mul_one,sub_sub_cancel]
  suffices h : ∃ q ∈ 𝓟, ∀ y, f y - f (π y) = d y * q y by
    obtain ⟨q,hq,hu⟩ := h
    exact ⟨q,hq,fun y ↦ by simpa only [hz _ (he y),sub_zero] using hu y⟩
  clear hz
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨b,rfl⟩ := hf
    refine ⟨fun _ ↦ b w,(𝓟).algebraMap_mem _,fun y ↦ ?_⟩
    change b y - b (y - d y • w) = d y * b w
    rw [map_sub,map_smul,smul_eq_mul,sub_sub_cancel]
  | algebraMap c =>
    exact ⟨0,(𝓟).zero_mem,fun y ↦ (sub_self _).trans (mul_zero _).symm⟩
  | add f g _ _ hf hg =>
    obtain ⟨p,hp,h⟩ := hf
    obtain ⟨q,hq,k⟩ := hg
    refine ⟨p+q,(𝓟).add_mem hp hq,fun y ↦ ?_⟩
    rw [Pi.add_apply,Pi.add_apply,Pi.add_apply,mul_add,← h,← k]
    ring
  | mul f g h₁ h₂ hf hg =>
    obtain ⟨p,hp,h⟩ := hf
    obtain ⟨q,hq,k⟩ := hg
    refine ⟨f*q+g*p-d*(p*q),(𝓟).sub_mem
      ((𝓟).add_mem ((𝓟).mul_mem h₁ hq) ((𝓟).mul_mem h₂ hp))
      ((𝓟).mul_mem hd ((𝓟).mul_mem hp hq)),fun y ↦ ?_⟩
    simp only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply,show f (π y) = f y - d y * p y from by rw [← h,sub_sub_cancel],
      show g (π y) = g y - d y * q y from by rw [← k,sub_sub_cancel]]
    ring

/-- A polynomial which is not identically zero on a hyperplane
can be cancelled on that hyperplane.

Blueprint: harish_chandra.hyperplane_divisor
-/
theorem hyperplane_nonzero {L : Dual ℂ Ω} {x : Ω} {p g : Ω → ℂ}
    (hp : p ∈ 𝓟) (hg : g ∈ 𝓟) (hn : ∃ y, L y = L x ∧ p y ≠ 0)
    (he : ∀ y, L y = L x → p y * g y = 0) :
    ∀ y, L y = L x → g y = 0 := by
  obtain ⟨v,hv,hu⟩ := hn
  intro y hy
  let u := y - v
  have hd (t : ℂ) : L (v + t • u) = L x := by
    simp only [u,map_add,map_smul,map_sub,hv,hy,sub_self,smul_zero,add_zero]
  have hi : {t : ℂ | p (v + t • u) = 0}.Finite := by
    by_contra hi
    have h := zero_on_infinite_line hi 0 _ (polynomial_along p hp v u) (fun _ ht ↦ ht)
    exact hu (by simpa using h)
  have h := zero_on_infinite_line hi.infinite_compl 1 _ (polynomial_along g hg v u)
    fun t ht ↦ (mul_eq_zero.mp (he _ (hd t))).resolve_left ht
  simpa [u] using h

end Langlands.HarishChandra
