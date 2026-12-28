import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.ConjugateCompactSections
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.ConjugateEvaluations

/-! # Conjugate-linear extensions of the compact evaluations -/

noncomputable section

open Langlands.RealCoveringGroups Module
open scoped ComplexConjugate

namespace Langlands.HarishChandra.Parabolic

variable {C L K H E F V W : Type*} [Group C] [Group L] [Group K] [Group H]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {G : ComplexAffineGroup K} {M : ComplexAffineGroup H}
  {s : L →* H} {r : C →* K} {τ : Representation ℂ H E}
  {η : Representation ℂ H F} {i : H →* K}
  {ρ : Representation ℂ K V} {π : Representation ℂ K W}

private theorem real_separates (hr : G.Dense r)
    (p : V →ₗ[ℂ] E) (hp : ∀ v, IsCompactSection G i τ (fun k ↦ p (ρ k v)))
    (hs : ∀ v, (∀ k, p (ρ k v) = 0) → v = 0)
    (v) (hv : ∀ k, p (ρ (r k) v) = 0) : v = 0 := by
  refine hs v (hr.ext_vector (f := fun k ↦ p (ρ k v)) (g := fun _ ↦ 0)
    (hp v).regular (fun l ↦ G.regular_const (l 0)) hv)

set_option maxHeartbeats 1900000 in
/-- Pointwise conjugation on real sections intertwines compact translations.

Blueprint: harish_chandra.real_compact_equivalence
-/
theorem real_compact_equivalence (hr : G.Dense r) (hs : M.Dense s)
    (hc : ∀ f : G.Coord, ∃ g : G.Coord, ∀ k, G.point (r k) g = conj (G.point (r k) f))
    (hi : ∀ f, G.Regular f → M.Regular (f ∘ i))
    (he : ∀ h, ∃ k, r k = i (s h))
    (hτ : M.IsRational τ) (hη : M.IsRational η)
    (D : E ≃ₗ⋆[ℂ] F) (hd : ∀ h x, D (τ (s h) x) = η (s h) (D x))
    (p : V →ₗ[ℂ] E) (q : W →ₗ[ℂ] F)
    (hp : ∀ v, IsCompactSection G i τ (fun k ↦ p (ρ k v)))
    (hq : ∀ w, IsCompactSection G i η (fun k ↦ q (π k w)))
    (hv : ∀ v, (∀ k, p (ρ k v) = 0) → v = 0)
    (hw : ∀ w, (∀ k, q (π k w) = 0) → w = 0)
    (hV : ∀ f, IsCompactSection G i τ f → ∃ v, ∀ k, p (ρ k v) = f k)
    (hW : ∀ f, IsCompactSection G i η f → ∃ w, ∀ k, q (π k w) = f k) :
    ∃ S : V ≃ₗ⋆[ℂ] W, (∀ k v, S (ρ (r k) v) = π (r k) (S v)) ∧ ∀ v, q (S v) = D (p v) := by
  refine conjugate_evaluations (ρ.comp r) (π.comp r) p q D (real_separates hr p hp hv)
    (real_separates hr q hq hw) ?_ ?_
  · intro v
    obtain ⟨f,hf,ha⟩ := (hp v).conjugate hr hs hc hi he hη D.toLinearMap hd
    obtain ⟨w,hw'⟩ := hW f hf
    exact ⟨w,fun k ↦ (hw' (r k)).trans (ha k)⟩
  intro w
  have hds (h) (x) : D.symm (η (s h) x) = τ (s h) (D.symm x) := by
    apply D.injective
    rw [D.apply_symm_apply,hd,D.apply_symm_apply]
  obtain ⟨f,hf,ha⟩ := (hq w).conjugate hr hs hc hi he hτ D.symm.toLinearMap hds
  obtain ⟨v,hv'⟩ := hV f hf
  exact ⟨v,fun k ↦ (hv' (r k)).trans (ha k)⟩

end Langlands.HarishChandra.Parabolic
