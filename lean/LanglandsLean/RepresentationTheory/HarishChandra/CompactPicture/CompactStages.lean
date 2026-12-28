import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactRealization
import LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.RegularFunctions

/-! # Compact restriction in stages -/

noncomputable section

open Langlands.RealCoveringGroups
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

variable {K H C V U E : Type*} [Group K] [Group H] [Group C]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U] [AddCommGroup E] [Module ℂ E]
  {π : Representation ℂ K V} {ρ : Representation ℂ H U} {τ : Representation ℂ C E}
  (i : H →* K) (m : C →* H)
  (a : IntertwiningMap (π.comp i) ρ) (b : IntertwiningMap (ρ.comp m) τ)
  (hb : ∀ u, (∀ h, b (ρ h u) = 0) → u = 0)

include hb in
/-- Separation for the two evaluations implies separation for the composite.

Blueprint: harish_chandra.compact_stages
-/
theorem separation_stages (ha : ∀ v, (∀ k, a (π k v) = 0) → v = 0)
    (v : V) (hv : ∀ k, b (a (π k v)) = 0) : v = 0 := by
  refine ha v fun k ↦ hb _ fun h ↦ ?_
  have he := hv (i h * k)
  rw [map_mul, Module.End.mul_apply] at he
  rw [← a.isIntertwining]
  exact he

set_option maxHeartbeats 600000 in
include hb in
/-- Surjectivity on regular compact sections passes to the composite.

Blueprint: harish_chandra.compact_stages
-/
theorem compact_stages {G : ComplexAffineGroup K} {D : ComplexAffineGroup H}
    (hi : ∀ f, G.Regular f → D.Regular (f ∘ i))
    (h₁ : ∀ f, IsCompactSection G i ρ f → ∃ v, ∀ k, a (π k v) = f k)
    (h₂ : ∀ f, IsCompactSection D m τ f → ∃ u, ∀ h, b (ρ h u) = f h)
    (f : K → E) (hf : IsCompactSection G (i.comp m) τ f) :
    ∃ v, ∀ k, b (a (π k v)) = f k := by
  have hr : f ∈ regularFunctions G E := ⟨hf.finite, hf.regular⟩
  have hsec (k : K) : IsCompactSection D m τ (fun h ↦ f (i h * k)) := by
    obtain ⟨S, hs, hs'⟩ := hf.finite
    refine ⟨?_, ⟨S, hs, fun h ↦ hs' _⟩, fun l ↦ hi _ ((regularFunctions.right hr k).2 l)⟩
    intro c h
    rw [map_mul, mul_assoc]
    exact hf.equivariant c (i h * k)
  choose u hu using fun k ↦ h₂ _ (hsec k)
  let j : U →ₗ[ℂ] H → E := LinearMap.pi fun h ↦ b.toLinearMap.comp (ρ h)
  have hj : Function.Injective j := by
    intro x y he
    refine sub_eq_zero.mp (hb _ fun h ↦ ?_)
    rw [map_sub, map_sub]
    exact sub_eq_zero.mpr (congrFun he h)
  obtain ⟨p, hp⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hj)
  let s : (K → E) →ₗ[ℂ] H → E := LinearMap.pi fun h ↦ LinearMap.proj (i h)
  have hv : u ∈ regularFunctions G U := by
    have he : u = (p.comp s) ∘ (fun k x ↦ f (x * k)) := by
      refine funext fun k ↦ ?_
      have hk : j (u k) = s (fun x ↦ f (x * k)) := funext (hu k)
      change u k = p (s (fun x ↦ f (x * k)))
      rw [← hk]
      exact (LinearMap.congr_fun hp (u k)).symm
    rw [he]
    exact regularFunctions.postcompose (regularFunctions.translate hr) (p.comp s)
  have he (h : H) (k : K) : u (i h * k) = ρ h (u k) := by
    refine hj (funext fun d ↦ ?_)
    change b (ρ d (u (i h * k))) = b (ρ d (ρ h (u k)))
    rw [hu, ← Module.End.mul_apply, ← map_mul, hu, map_mul, mul_assoc]
  obtain ⟨v, hv'⟩ := h₁ u ⟨he, hv.1, hv.2⟩
  refine ⟨v, fun k ↦ ?_⟩
  rw [hv']
  simpa only [map_one, one_mul, Module.End.one_apply] using hu k 1

end Langlands.HarishChandra.Parabolic
