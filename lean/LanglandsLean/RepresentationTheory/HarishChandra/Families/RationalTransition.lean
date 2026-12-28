import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.OrdinaryParameters

/-! # Change of chamber as a rational family -/

noncomputable section

open Langlands.RealCoveringGroups Module Representation

namespace Langlands.HarishChandra

variable {K V W E : Type*} [Group K]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup E] [Module ℂ E]
  {ρ : Representation ℂ K V} {τ : Representation ℂ K W} {κ : Representation ℂ K E}


namespace HasOperatorValue

variable {Ω : Type*} {R : Subalgebra ℂ (Ω → ℂ)}

variable {x : Ω} {S : Set Ω} {G : ComplexAffineGroup K}
  {A : Ω → ρ.IntertwiningMap τ} {T : ρ.IntertwiningMap τ}
  {C : Ω → ρ.IntertwiningMap κ} {U : ρ.IntertwiningMap κ}
  {B : Ω → τ.IntertwiningMap ρ}

private theorem transition_at {y : Ω} (hy : y ∈ S)
    (hi : Function.Injective (A y)) (hb : ∀ z ∈ S, ∀ w, A z (B z w) = w)
    (w : W) (f : Dual ℂ E)
    (L : Submodule ℂ V) [Module.Finite ℂ L] (hL : ∀ z, B z w ∈ L)
    (ha : ∀ v : L, ∀ l : Dual ℂ W, (fun z ↦ l (A z v.val)) ∈ regularAtPoint R S y)
    (hc : ∀ v : L, (fun z ↦ f (C z v.val)) ∈ regularAtPoint R S y) :
    (fun z ↦ f (C z (B z w))) ∈ regularAtPoint R S y := by
  let l := fun (i : Dual ℂ W) z ↦ i.comp ((A z).toLinearMap.comp L.subtype)
  let v : Ω → L := fun z ↦ ⟨B z w,hL z⟩
  have h₀ (a : L) (ha : ∀ i, l i y a = 0) : a = 0 := by
    have h := (Module.forall_dual_apply_eq_zero_iff ℂ _).mp (show ∀ i : Dual ℂ W,
      i (A y a.val) = 0 from ha)
    exact Subtype.ext (hi (h.trans (map_zero _).symm))
  exact regular_solution hy l (fun i a ↦ ha a i) h₀
    (fun i _ ↦ i w) (fun i ↦ (regularAtPoint R S y).algebraMap_mem (i w))
    v (fun z hz i ↦ congrArg i (hb z hz w))
    (fun z ↦ f.comp ((C z).toLinearMap.comp L.subtype)) hc

/-- Every matrix coefficient has an ordinary point of regularity, and
hence a rational expression with a nonzero denominator.

Blueprint: harish_chandra.rational_transition
-/
theorem rational_transition (hA : HasOperatorValue R S x A T)
    (hC : HasOperatorValue R S x C U)
    (hG : G.IsReductive) (hr : G.IsRational ρ) (ht : G.IsRational τ)
    (hv : G.FiniteMultiplicities ρ) (hw : G.FiniteMultiplicities τ)
    (he : G.FiniteMultiplicities κ) (hs : ∀ p ∈ R, (∀ z ∈ S, p z = 0) → p x = 0)
    (hi : ∀ z ∈ S, Function.Injective (A z)) (hb : ∀ z ∈ S, ∀ w, A z (B z w) = w)
    (w : W) (f : Dual ℂ E) :
    ∃ y ∈ S, (fun z ↦ f (C z (B z w))) ∈ regularAtPoint R S y := by
  obtain ⟨L,hL,hl⟩ := finite_images hG hv ht w
  obtain ⟨D,hD,hd,ha⟩ := hA.ordinary_parameters hG hr hw L
  obtain ⟨F,hF,hf,hc⟩ := hC.ordinary_parameters hG hr he L
  obtain ⟨y,hy,hn⟩ : ∃ y ∈ S, (D * F) y ≠ 0 := by
    by_contra! hh
    exact mul_ne_zero hd hf (hs _ (R.mul_mem hD hF) hh)
  rw [Pi.mul_apply,mul_ne_zero_iff] at hn
  exact ⟨y,hy,transition_at hy (hi y hy) hb w f L (fun z ↦ hl (B z))
    (ha y hy hn.1) (fun v ↦ hc y hy hn.2 v f)⟩

/-- A regular value at a point of the given set equals the actual map.

Blueprint: harish_chandra.rational_transition
-/
theorem at_mem (h : HasOperatorValue R S x A T) (hx : x ∈ S) : A x = T := by
  refine DFunLike.ext _ _ fun v ↦ sub_eq_zero.mp ?_
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro f
  obtain ⟨_,_,_,_,hp,he,hv⟩ := h v f
  rw [map_sub]
  exact sub_eq_zero.mpr (mul_left_cancel₀ hp ((he x hx).trans hv.symm))

private theorem insert_value [DecidableEq Ω] (hA : HasOperatorValue R S x A T)
    (v : V) (f : Dual ℂ W) :
    (fun z ↦ f (Function.update A x T z v)) ∈ regularAtPoint R (insert x S) x := by
  obtain ⟨p,hp,q,hq,hx,he,hv⟩ := hA v f
  refine ⟨p,hp,q,hq,hx,?_,?_⟩
  · intro z hz
    by_cases h : z = x
    · subst z
      simpa only [Function.update_self] using hv
    simpa only [Function.update_of_ne h] using he z (hz.resolve_left h)
  · simpa only [Function.update_self] using hv

/-- If the specialization of the denominator operator is invertible,
the transition has the expected value.

Blueprint: harish_chandra.rational_transition
-/
theorem regular_transition (hA : HasOperatorValue R S x A T)
    (hC : HasOperatorValue R S x C U)
    (hG : G.IsReductive) (ht : G.IsRational τ) (hv : G.FiniteMultiplicities ρ)
    (hb : ∀ z ∈ S, ∀ w, A z (B z w) = w)
    (D : τ.IntertwiningMap ρ) (hi : Function.Injective T) (hd : ∀ w, T (D w) = w) :
    HasOperatorValue R S x (fun z ↦ (C z).comp (B z)) (U.comp D) := by
  classical
  let A' := Function.update A x T
  let B' := Function.update B x D
  let C' := Function.update C x U
  have h₁ : Function.Injective (A' x) := by simpa only [A',Function.update_self] using hi
  have h₂ (z) (hz : z ∈ insert x S) (w) : A' z (B' z w) = w := by
    by_cases h : z = x
    · subst z
      simpa only [A',B',Function.update_self] using hd w
    simpa only [A',B',Function.update_of_ne h] using hb z (hz.resolve_left h) w
  intro w f
  obtain ⟨L,hL,hl⟩ := finite_images hG hv ht w
  have he : HasRegularValue R (insert x S) x (fun z ↦ f (C' z (B' z w))) (f (C' x (B' x w))) :=
    transition_at (C := C') (Set.mem_insert _ _) h₁ h₂ w f L (fun z ↦ hl (B' z))
      (fun v ↦ insert_value hA v.val) (fun v ↦ insert_value hC v.val f)
  obtain ⟨p,hp,q,hq,h₀,hz,hx'⟩ := he
  refine ⟨p,hp,q,hq,h₀,fun z hs ↦ ?_,?_⟩
  · change p z * f (C z (B z w)) = q z
    by_cases hn : z = x
    · subst z
      have hw : B x w = D w := hi (by rw [hd,← hA.at_mem hs,hb x hs])
      rw [hC.at_mem hs,hw]
      simpa only [C',B',Function.update_self] using hx'
    simpa only [C',B',Function.update_of_ne hn] using hz z (Set.mem_insert_of_mem _ hs)
  · change p x * f (U (D w)) = q x
    simpa only [C',B',Function.update_self] using hx'

end HasOperatorValue

end Langlands.HarishChandra
