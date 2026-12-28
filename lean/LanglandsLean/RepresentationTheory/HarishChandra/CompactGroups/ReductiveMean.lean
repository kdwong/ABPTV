import LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.ConjugateAverage
import Mathlib.LinearAlgebra.Projection

/-! # Complete reducibility from a normalized mean -/

noncomputable section

open Langlands.RealCoveringGroups Module

namespace Langlands.HarishChandra

variable {K : Type*} [Group K] {G : ComplexAffineGroup K}

set_option maxHeartbeats 1650000 in
/-- The average of a projection along conjugation gives an invariant complement.

Blueprint: harish_chandra.reductive_mean
-/
theorem reductive_of_mean (m : Dual ℂ G.Coord)
    (h₀ : ∀ c, m (algebraMap ℂ G.Coord c) = c)
    (hm : ∀ k f g, (∀ x, G.point x g = G.point (k*x) f) → m g = m f) :
    G.IsReductive := by
  intro V _ _ _ ρ hρ
  constructor
  intro W
  obtain ⟨s,hs⟩ := W.toSubmodule.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr W.toSubmodule.subtype_injective)
  let P : End ℂ V := W.toSubmodule.subtype.comp s
  have hp : LinearMap.IsProj W.toSubmodule P :=
    ⟨fun v ↦ (s v).property,fun v hv ↦ congrArg W.toSubmodule.subtype
      (LinearMap.congr_fun hs ⟨v,hv⟩)⟩
  obtain ⟨T,hT⟩ := conjugate_average hρ P m
  have he {u v : V} (h : ∀ l : Dual ℂ V, l u = l v) : u = v := by
    apply sub_eq_zero.mp
    exact (forall_dual_apply_eq_zero_iff ℂ _).mp fun l ↦ by rw [map_sub,h,sub_self]
  have ht (k : K) (v : V) : T (ρ k v) = ρ k (T v) := by
    apply he
    intro l
    obtain ⟨f,hf,hf'⟩ := hT (ρ k v) l
    obtain ⟨g,hg,hg'⟩ := hT v (l.comp (ρ k))
    rw [← hf',← LinearMap.comp_apply l (ρ k),← hg']
    symm
    apply hm k
    intro x
    rw [hf,hg,mul_inv_rev,LinearMap.comp_apply,← End.mul_apply,← map_mul]
    rw [← End.mul_apply (ρ (x⁻¹*k⁻¹)) (ρ k),← map_mul,mul_assoc,inv_mul_cancel,mul_one]
  have hproj : LinearMap.IsProj W.toSubmodule T := by
    constructor
    · intro v
      apply hp.mem_iff_map_id.mpr
      apply he
      intro l
      obtain ⟨f,hf,hf'⟩ := hT v (l.comp P)
      obtain ⟨g,hg,hg'⟩ := hT v l
      rw [← LinearMap.comp_apply l P,← hf',← hg']
      apply congrArg m
      refine G.separates fun k ↦ ?_
      rw [hf,hg,LinearMap.comp_apply,hp.map_id _ (W.apply_mem_toSubmodule k (hp.map_mem _))]
    · intro v hv
      apply he
      intro l
      obtain ⟨f,hf,hf'⟩ := hT v l
      have hf₀ : f = algebraMap ℂ G.Coord (l v) := by
        refine G.separates fun k ↦ ?_
        rw [hf,hp.map_id _ (W.apply_mem_toSubmodule k⁻¹ hv),← End.mul_apply,← map_mul,
          mul_inv_cancel,map_one,End.one_apply,AlgHom.commutes]
        rfl
      rw [← hf',hf₀,h₀]
  let a : ρ.IntertwiningMap ρ := ⟨T,fun k ↦ LinearMap.ext (ht k)⟩
  have hc := hproj.isCompl
  exact ⟨a.ker _ _,disjoint_iff.mpr (Subrepresentation.toSubmodule_injective hc.inf_eq_bot),
    codisjoint_iff.mpr (Subrepresentation.toSubmodule_injective hc.sup_eq_top)⟩

end Langlands.HarishChandra
