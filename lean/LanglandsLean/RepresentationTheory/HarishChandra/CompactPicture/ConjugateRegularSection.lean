import LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.RegularFunctions

/-! # Conjugation of regular sections on a compact real form -/

noncomputable section

open Langlands.RealCoveringGroups Module
open scoped ComplexConjugate

namespace Langlands.HarishChandra

variable {C K E F : Type*} [Group C] [Group K] [AddCommGroup E] [Module ℂ E]
  [AddCommGroup F] [Module ℂ F] {G : ComplexAffineGroup K} {r : C →* K}

set_option maxHeartbeats 1600000 in
/-- Applying an antilinear map on real compact points gives a regular extension.

Blueprint: harish_chandra.conjugate_regular_section
-/
theorem regularFunctions.conjugate
    (hc : ∀ f : G.Coord, ∃ g : G.Coord, ∀ k, G.point (r k) g = conj (G.point (r k) f))
    {f : K → E} (hf : f ∈ regularFunctions G E) (D : E →ₗ⋆[ℂ] F) :
    ∃ g ∈ regularFunctions G F, ∀ k, g (r k) = D (f (r k)) := by
  obtain ⟨⟨S,hS,hs⟩,hr⟩ := hf
  obtain ⟨p,hp⟩ := S.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr S.subtype_injective)
  let b := finBasis ℂ S
  choose a ha using fun i ↦ hr ((b.coord i).comp p)
  choose c hconj using fun i ↦ hc (a i)
  let g := ∑ i, fun k ↦ G.point k (c i) • D (b i).val
  refine ⟨g,Submodule.sum_mem _ (fun i _ ↦ ?_),fun k ↦ ?_⟩
  · refine ⟨⟨Submodule.span ℂ {D (b i).val},inferInstance,
      fun k ↦ Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))⟩,fun l ↦ ?_⟩
    refine ⟨c i * algebraMap ℂ G.Coord (l (D (b i).val)),fun k ↦ ?_⟩
    simp only [map_mul,AlgHom.commutes,map_smul,smul_eq_mul]
    rfl
  have he : (∑ i, G.point (r k) (a i) • (b i).val) = f (r k) := by
    simp only [ha,LinearMap.comp_apply]
    have eq := congrArg S.subtype (b.sum_repr (p (f (r k))))
    rw [map_sum] at eq
    simp only [map_smul,Submodule.subtype_apply] at eq
    exact eq.trans (congrArg Subtype.val (LinearMap.congr_fun hp (⟨_,hs (r k)⟩ : S)))
  unfold g
  rw [← he,map_sum]
  simp only [Finset.sum_apply,hconj,map_smulₛₗ]

end Langlands.HarishChandra
