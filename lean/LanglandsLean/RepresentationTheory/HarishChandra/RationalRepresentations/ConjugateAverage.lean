import LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.RegularOrbits

/-! # Averaging an endomorphism by its regular coefficients -/

noncomputable section

open Langlands.RealCoveringGroups Module

namespace Langlands.HarishChandra

variable {K V : Type*} [Group K] {G : ComplexAffineGroup K}
  [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] {ρ : Representation ℂ K V}

set_option maxHeartbeats 1300000 in
/-- Apply a linear functional on the coordinate algebra to the conjugates of a map.

Blueprint: harish_chandra.conjugate_average
-/
theorem conjugate_average (h : G.IsRational ρ) (P : End ℂ V) (m : Dual ℂ G.Coord) :
    ∃ T : End ℂ V, ∀ v (l : Dual ℂ V), ∃ f : G.Coord,
      (∀ k, G.point k f = l (ρ k (P (ρ k⁻¹ v)))) ∧ m f = l (T v) := by
  have hr (v : V) (l : Dual ℂ V) :
      ∃ f : G.Coord, ∀ k, G.point k f = l (ρ k (P (ρ k⁻¹ v))) := by
    have hf : (fun k ↦ P (ρ k v)) ∈ regularFunctions G V :=
      ⟨⟨⊤,inferInstance,fun _ ↦ Submodule.mem_top⟩,fun g ↦ h.2 v (g.comp P)⟩
    obtain ⟨f,hf⟩ := (regularFunctions.inverse_translate h hf).2 l
    exact ⟨HopfAlgebra.antipode ℂ f,fun k ↦ by simp only [← point_inv,hf,inv_inv]⟩
  choose f hf using hr
  let d (v : V) : Dual ℂ (Dual ℂ V) :=
    { toFun l := m (f v l)
      map_add' l g := by
        rw [← map_add]
        exact congrArg m (G.separates fun k ↦ by rw [map_add,hf,hf,hf,LinearMap.add_apply])
      map_smul' c l := by
        rw [RingHom.id_apply,← map_smul]
        exact congrArg m (G.separates fun k ↦ by rw [map_smul,hf,hf,LinearMap.smul_apply]) }
  let D : V →ₗ[ℂ] Dual ℂ (Dual ℂ V) :=
    { toFun := d
      map_add' u v := LinearMap.ext fun l ↦ by
        change m (f (u+v) l) = m (f u l) + m (f v l)
        rw [← map_add]
        exact congrArg m (G.separates fun k ↦ by simp only [map_add,hf])
      map_smul' c v := LinearMap.ext fun l ↦ by
        change m (f (c • v) l) = c • m (f v l)
        rw [← map_smul]
        exact congrArg m (G.separates fun k ↦ by simp only [map_smul,hf]) }
  exact ⟨(Module.evalEquiv ℂ V).symm.toLinearMap.comp D,fun v l ↦
    ⟨f v l,hf v l,(Module.apply_evalEquiv_symm_apply ℂ V l (D v)).symm⟩⟩

end Langlands.HarishChandra
