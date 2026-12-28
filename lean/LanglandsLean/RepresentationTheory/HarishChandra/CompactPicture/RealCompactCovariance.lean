import LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.RegularFunctions
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactRealization
import LanglandsLean.RepresentationTheory.HarishChandra.MatrixCoefficients.InvariantCoefficient

/-! # Equivariance on dense compact subgroups -/

noncomputable section

open Langlands.RealCoveringGroups Module

namespace Langlands.HarishChandra.Parabolic

variable {C L K H F : Type*} [Group C] [Group L] [Group K] [Group H]
  [AddCommGroup F] [Module ℂ F] {G : ComplexAffineGroup K} {M : ComplexAffineGroup H}
  {s : L →* H} {r : C →* K} {τ : Representation ℂ H F} {i : H →* K}

set_option maxHeartbeats 1200000 in
/-- Equivariance tested on real compact points gives an algebraic compact section.

Blueprint: harish_chandra.real_compact_covariance
-/
theorem real_compact_covariance (hr : G.Dense r) (hs : M.Dense s)
    (hi : ∀ f, G.Regular f → M.Regular (f ∘ i)) (hτ : M.IsRational τ)
    {f : K → F} (hf : f ∈ regularFunctions G F)
    (he : ∀ h k, f (i (s h) * r k) = τ (s h) (f (r k))) :
    IsCompactSection G i τ f := by
  have ha (h : L) : ∀ k, f (i (s h) * k) = τ (s h) (f k) := by
    refine hr.ext_vector (f := fun k ↦ f (i (s h) * k)) (g := fun k ↦ τ (s h) (f k))
      (fun l ↦ ?_) (fun l ↦ hf.2 (l.comp (τ (s h)))) (he h)
    obtain ⟨a,ha⟩ := hf.2 l
    obtain ⟨b,hb,_⟩ := Orbit.invariant_value G 0 a (i (s h))
    exact ⟨b,fun k ↦ (hb k).trans (ha _)⟩
  refine ⟨fun h k ↦ ?_,hf.1,hf.2⟩
  have h₀ := regularFunctions.right hf k
  exact hs.ext_vector (f := fun h ↦ f (i h * k)) (g := fun h ↦ τ h (f k))
    (fun l ↦ hi _ (h₀.2 l)) (hτ.2 (f k)) (fun x ↦ ha x k) h

end Langlands.HarishChandra.Parabolic
