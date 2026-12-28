import LanglandsLean.RepresentationTheory.HarishChandra.Modules.AdmissibleCommutant

/-! # Density on a finite dimensional summand -/

noncomputable section

open Langlands.RealCoveringGroups Representation Module
open scoped Classical

namespace Langlands.HarishChandra

variable {K V M U : Type*} [Group K] [Monoid M] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
  {G : ComplexAffineGroup K} {ρ : Representation ℂ K V}

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
/-- Jacobson density on a finite dimensional summand of an admissible simple module.

Blueprint: harish_chandra.compressed_density
-/
theorem compressed_density (hG : G.IsReductive) (h : G.IsRational ρ)
    (ha : G.FiniteMultiplicities ρ) (π : Representation ℂ M V) [π.IsIrreducible]
    (hk : ∀ k, ∃ m, ρ k = π m) (j : U →ₗ[ℂ] V) (p : V →ₗ[ℂ] U)
    (hp : ∀ u, p (j u) = u) (T : End ℂ U) :
    ∃ r : MonoidAlgebra ℂ M, p.comp ((π.asAlgebraHom r).comp j) = T := by
  let B := j.comp (T.comp p)
  let A : End (End (MonoidAlgebra ℂ M) π.asModule) π.asModule :=
    { toFun := fun v ↦ π.asModuleEquiv.symm (B (π.asModuleEquiv v))
      map_add' := fun x y ↦ by simp only [map_add]
      map_smul' := fun a v ↦ by
        obtain ⟨c,hc⟩ := scalar_of_admissible hG h ha hk
          ((IntertwiningMap.equivLinearMapAsModule π π).symm a)
        have hs (x : π.asModule) : a • x = c • x := hc x
        change π.asModuleEquiv.symm (B (π.asModuleEquiv (a • v))) =
          a • π.asModuleEquiv.symm (B (π.asModuleEquiv v))
        rw [hs,hs,map_smul,map_smul,map_smul] }
  obtain ⟨s,hs⟩ := Module.Finite.fg_top (R := ℂ) (M := U)
  obtain ⟨r,hr⟩ := jacobson_density A (s.image fun v ↦ π.asModuleEquiv.symm (j v))
  refine ⟨r,LinearMap.ext fun v ↦ LinearMap.eqOn_span (s := (s : Set U)) ?_ (hs.symm ▸
    (show v ∈ (⊤ : Submodule ℂ U) from Submodule.mem_top))⟩
  intro u hu
  have eq := congrArg π.asModuleEquiv (hr _ (Finset.mem_image_of_mem _ hu))
  rw [π.asModuleEquiv_map_smul,π.asModuleEquiv.apply_symm_apply] at eq
  change B (j u) = π.asAlgebraHom r (j u) at eq
  change p (π.asAlgebraHom r (j u)) = T u
  rw [← eq]
  simp only [B,LinearMap.comp_apply,hp]

end Langlands.HarishChandra
