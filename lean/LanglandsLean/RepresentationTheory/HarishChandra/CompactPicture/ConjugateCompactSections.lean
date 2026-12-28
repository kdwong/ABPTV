import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.ConjugateRegularSection
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.RealCompactCovariance

/-! # Conjugation of compact sections for a real equivariant map -/

noncomputable section

open Langlands.RealCoveringGroups Module
open scoped ComplexConjugate

namespace Langlands.HarishChandra.Parabolic

variable {C L K H E F : Type*} [Group C] [Group L] [Group K] [Group H]
  [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  {G : ComplexAffineGroup K} {M : ComplexAffineGroup H}
  {s : L →* H} {r : C →* K} {τ : Representation ℂ H E}
  {η : Representation ℂ H F} {i : H →* K}

/-- On the compact form, apply the conjugate-linear map to the fibers.
The resulting section extends regularly to the algebraic compact group.

Blueprint: harish_chandra.conjugate_compact_sections
-/
theorem IsCompactSection.conjugate (hr : G.Dense r) (hs : M.Dense s)
    (hc : ∀ f : G.Coord, ∃ g : G.Coord, ∀ k, G.point (r k) g = conj (G.point (r k) f))
    (hi : ∀ f, G.Regular f → M.Regular (f ∘ i))
    (he : ∀ h, ∃ k, r k = i (s h)) (hη : M.IsRational η)
    (D : E →ₗ⋆[ℂ] F) (hd : ∀ h x, D (τ (s h) x) = η (s h) (D x))
    {f : K → E} (hf : IsCompactSection G i τ f) :
    ∃ g, IsCompactSection G i η g ∧ ∀ k, g (r k) = D (f (r k)) := by
  obtain ⟨g,hg,h₀⟩ := regularFunctions.conjugate hc
    (show f ∈ regularFunctions G E from ⟨hf.finite,hf.regular⟩) D
  refine ⟨g,real_compact_covariance hr hs hi hη hg ?_,h₀⟩
  intro h k
  obtain ⟨a,ha⟩ := he h
  rw [← ha,← map_mul,h₀,h₀,map_mul,ha,hf.equivariant,hd]

end Langlands.HarishChandra.Parabolic
