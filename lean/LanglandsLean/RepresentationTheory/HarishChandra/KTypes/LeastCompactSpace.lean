import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.RestrictedLaplacian
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.OrthogonalCasimir
import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.SublevelMinimum
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.CompactEnlargement

/-! # Least compact eigenspaces in pair submodules -/

noncomputable section

open Langlands.RealCoveringGroups
open scoped Classical

namespace Langlands.HarishChandra.Casimir

attribute [local instance 100] LieRing.ofAssociativeRing

universe v

variable {K g ι : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g] [Fintype ι]
variable {P : HarishChandraPair K g} {z : ι → P.group.Lie}
  {V : Type v} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V} {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V}

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "C₀" => laplacian (fun i ↦ σ (P.embedding (z i)))

/-- A nonzero pair submodule contains a finite compact submodule of
least compact Casimir eigenvalue.

Blueprint: harish_chandra.least_compact_space
-/
theorem IsCompactForm.least_space (hz : IsCompactForm.{v,_,_,_} P z)
    (h : IsGKModule P ρ σ)
    (hf : ∀ b, Module.Finite ℂ (sublevel (fun i ↦ σ (P.embedding (z i))) b))
    (S : Subrepresentation (joint ρ σ)) {x : V} (hx : x ∈ S) (hx₀ : x ≠ 0) :
    ∃ (c : ℝ) (W : Subrepresentation ρ),
      Module.Finite ℂ W.toSubmodule ∧ W.toSubmodule ≤ S.toSubmodule ∧
      (∃ w ∈ W, w ≠ 0) ∧ (∀ w ∈ W, C₀ w = (c : ℂ) • w) ∧
      ∀ r : ℝ, ∀ y ∈ S, y ≠ 0 → C₀ y = (r : ℂ) • y → c ≤ r := by
  let : Module ℝ V := Module.restrictScalars ℝ ℂ V
  let : IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V
  have hk (k : K) : S.toSubmodule ≤ S.toSubmodule.comap (ρ k) :=
    fun _ hv ↦ S.apply_mem_toSubmodule (FreeMonoid.of (.inl k)) hv
  have hl : Submodule.span ℂ {x} ≤ S.toSubmodule := by
    apply Submodule.span_le.mpr
    rintro _ (rfl : _ = x)
    exact hx
  obtain ⟨U,hu,hs,hfin⟩ := finite_enlargement h.1.1 hk hl (by infer_instance)
  let w : U.toSubmodule := ⟨x,hu (Submodule.mem_span_singleton_self x)⟩
  have hw : w ≠ 0 := fun hh ↦ hx₀ (congrArg Subtype.val hh)
  obtain ⟨r,v,hv,hv₀,he⟩ := hz.real_eigenvector h U hw
  obtain ⟨c,⟨y,hy,hy₀,hyc⟩,hc⟩ := least_real (S := (S.toSubmodule : Set V)) hf
    ⟨r,v,hs hv,hv₀,he⟩
  let W : Subrepresentation ρ :=
    ⟨S.toSubmodule ⊓ (C₀).eigenspace (c : ℂ), fun k v hv ↦ by
      refine ⟨hk k hv.1,Module.End.mem_eigenspace_iff.mpr ?_⟩
      rw [← hz.laplacian_map h,Module.End.mem_eigenspace_iff.mp hv.2,map_smul]⟩
  have eh (v) (hv : v ∈ W) : C₀ v = (c : ℂ) • v := Module.End.mem_eigenspace_iff.mp hv.2
  have hw' : W.toSubmodule ≤ sublevel (fun i ↦ σ (P.embedding (z i))) c :=
    fun _ hv ↦ mem_sublevel le_rfl (eh _ hv)
  have := hf c
  exact ⟨c,W,Module.Finite.of_injective (Submodule.inclusion hw')
    (Submodule.inclusion_injective _),inf_le_left,
    ⟨y,⟨hy,Module.End.mem_eigenspace_iff.mpr hyc⟩,hy₀⟩,eh,hc⟩

end Langlands.HarishChandra.Casimir
