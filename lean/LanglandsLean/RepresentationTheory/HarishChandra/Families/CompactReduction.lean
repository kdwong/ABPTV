import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.RegularSections
import LanglandsLean.RepresentationTheory.HarishChandra.Families.CentralTranslate
import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.PolynomialReduction

/-! # From polynomial sections to constant sections under admissibility -/

noncomputable section

open Module Langlands.RealCoveringGroups Representation

namespace Langlands.HarishChandra

variable {K V M : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M]
  {ρ : Representation ℂ K V} {g : (ℂ → V) →ₗ[ℂ] M}
  {R : Submodule ℂ M} {T : End ℂ M} {F : Submodule ℂ M}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
/-- Polynomial lifts of all vectors control the constant sections.

Blueprint: harish_chandra.compact_reduction
-/
theorem regularSections.constant_values {G : ComplexAffineGroup K}
    (hG : G.IsReductive) (h : G.IsRational ρ) (ha : G.FiniteMultiplicities ρ)
    (hg : ∀ x : ℂ → V, g (fun t ↦ t • x t) = T (g x))
    (h₀ : regularSections.values ρ g (regularSpan T F) = ⊤) (v : V) :
    g (fun _ ↦ v) ∈ regularSpan T F := by
  obtain ⟨U,hU,hv,_,p,hp,hc⟩ := finite_projection hG h ha v v
  let L : (ℂ → U.toSubmodule) →ₗ[ℂ] M :=
    { toFun := fun x ↦ g (fun t ↦ (x t).val)
      map_add' := fun x y ↦ map_add g (fun t ↦ (x t).val) (fun t ↦ (y t).val)
      map_smul' := fun c x ↦ map_smul g c (fun t ↦ (x t).val) }
  let f : U.toSubmodule →ₗ[ℂ] M :=
    { toFun := fun w ↦ g (fun _ ↦ w.val)
      map_add' := fun x y ↦ map_add g (fun _ ↦ x.val) (fun _ ↦ y.val)
      map_smul' := fun c x ↦ map_smul g c (fun _ ↦ x.val) }
  have he : ∀ w : U.toSubmodule, ∃ x ∈ polynomialVectors U.toSubmodule,
      x 0 = w ∧ L x ∈ regularSpan T F := by
    intro w
    obtain ⟨x,hx,hx₀⟩ := regularSections.mem_values.mp
      (show w.val ∈ regularSections.values ρ g (regularSpan T F)
        from h₀.symm ▸ Submodule.mem_top)
    refine ⟨_,polynomialVectors.post p.toLinearMap hx.1,?_,?_⟩
    · change p (x 0) = w
      rw [hx₀,hp]
    obtain ⟨A,hA,hxA⟩ := polynomialVectors.finite hx.1
    exact central_translate_span (P := U.toSubmodule.subtype.comp p.toLinearMap)
      (h.semisimple hG) hc x A hxA ((regularSpan T F).comap g) hx.2
  exact polynomialVectors.reduce_finite L f (fun x ↦ hg (fun t ↦ (x t).val))
    (fun _ ↦ rfl) he (LinearMap.mem_range_self f ⟨v,hv⟩)

end Langlands.HarishChandra
