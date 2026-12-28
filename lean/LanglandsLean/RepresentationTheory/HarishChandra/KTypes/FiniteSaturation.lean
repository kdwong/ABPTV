import LanglandsLean.RepresentationTheory.HarishChandra.Duality.DualSeparation
import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.FiniteProjection

/-! # Preservation of submodules by central compact projections -/

noncomputable section

open Langlands.RealCoveringGroups Representation Module

namespace Langlands.HarishChandra

variable {K V M : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V} {U : Subrepresentation ρ}
  (hs : IsSemisimpleRepresentation ρ) (p : ρ.IntertwiningMap U.toRepresentation)
  (hc : ∀ (T : ρ.IntertwiningMap ρ) x, T (p x).val = (p (T x)).val)
  (B : Subrepresentation ρ)

include hs hc

/-- A central compact projection preserves every compact submodule.

Blueprint: harish_chandra.finite_saturation
-/
theorem central_preserves {v : V} (hv : v ∈ B) : (p v).val ∈ B := by
  obtain ⟨r,hr⟩ := equivariant_retraction hs B
  let i : B.toRepresentation.IntertwiningMap ρ := ⟨B.toSubmodule.subtype, fun _ ↦ rfl⟩
  have h := hc (i.comp r) v
  change (r (p v).val).val = (p (r v).val).val at h
  rw [show r v = ⟨v,hv⟩ from hr ⟨v,hv⟩] at h
  exact h ▸ (r (p v).val).property

/-- If the projected operators span all endomorphisms, a stable submodule
meeting the summand nontrivially contains it.

Blueprint: harish_chandra.finite_saturation
-/
theorem saturate_projection (π : M → End ℂ V)
    (hB : ∀ m v, v ∈ B → π m v ∈ B)
    (hd : Submodule.span ℂ (Set.range fun m ↦
      p.toLinearMap.comp ((π m).comp U.toSubmodule.subtype)) = ⊤)
    (u : U.toSubmodule) (hu : u.val ∈ B) (hn : u ≠ 0) : U ≤ B := by
  have h (T : End ℂ U.toSubmodule) : (T u).val ∈ B := by
    have ht : T ∈ Submodule.span ℂ (Set.range fun m ↦
        p.toLinearMap.comp ((π m).comp U.toSubmodule.subtype)) := hd.symm ▸ Submodule.mem_top
    induction ht using Submodule.span_induction with
    | mem T hT =>
      obtain ⟨m,rfl⟩ := hT
      exact central_preserves hs p hc B (hB m _ hu)
    | zero => exact B.toSubmodule.zero_mem
    | add f g _ _ hf hg => exact B.toSubmodule.add_mem hf hg
    | smul c f _ hf => exact B.toSubmodule.smul_mem c hf
  intro v hv
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero ℂ hn
  have he := h (f.smulRight ((f u)⁻¹ • (⟨v,hv⟩ : U.toSubmodule)))
  rwa [LinearMap.smulRight_apply,smul_inv_smul₀ hf] at he

end Langlands.HarishChandra
