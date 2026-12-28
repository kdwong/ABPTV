import LanglandsLean.RepresentationTheory.HarishChandra.Modules.PairActions
import Mathlib.RingTheory.Finiteness.Lattice

/-! # Finite compact submodules containing the first Lie translates -/

noncomputable section

open Langlands.RealCoveringGroups Representation

namespace Langlands.HarishChandra.Casimir

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V}

/-- Enlarge a finite-dimensional subspace inside a compact submodule.

Blueprint: harish_chandra.compact_enlargement
-/
theorem finite_enlargement (h : IsLocallyFinite ρ) {S L : Submodule ℂ V}
    (hs : ∀ k, S ≤ S.comap (ρ k)) (hl : L ≤ S) (hf : Module.Finite ℂ L) :
    ∃ U : Subrepresentation ρ, L ≤ U.toSubmodule ∧ U.toSubmodule ≤ S ∧
      Module.Finite ℂ U.toSubmodule := by
  obtain ⟨F,hF,he⟩ := Submodule.fg_def.mp (Module.Finite.iff_fg.mp hf)
  have := hF.to_subtype
  choose W hw hfin using fun x : F ↦ h x.val
  let M := ⨆ x : F, (W x).toSubmodule
  have hm (k) : M ≤ M.comap (ρ k) := by
    refine iSup_le fun x v hv ↦ ?_
    exact (le_iSup (fun x ↦ (W x).toSubmodule) x) ((W x).apply_mem_toSubmodule k hv)
  let U : Subrepresentation ρ := ⟨M ⊓ S,fun k _ hx ↦ ⟨hm k hx.1,hs k hx.2⟩⟩
  have hm' : Module.Finite ℂ M := by unfold M; infer_instance
  refine ⟨U,le_inf ?_ hl, inf_le_right,
    Module.Finite.of_injective (Submodule.inclusion (show M ⊓ S ≤ M from inf_le_left))
      (Submodule.inclusion_injective _)⟩
  rw [← he]
  exact Submodule.span_le.mpr fun x hx ↦
    (le_iSup (fun x ↦ (W x).toSubmodule) ⟨x,hx⟩) (hw _)

variable {g ι : Type*} [LieRing g] [LieAlgebra ℂ g] [Finite ι]
  {P : HarishChandraPair K g} {σ : g →ₗ⁅ℂ⁆ Module.End ℂ V}

/-- A single finite compact submodule containing the required Lie translates.

Blueprint: harish_chandra.compact_enlargement
-/
theorem compact_enlargement (h : IsGKModule P ρ σ) (S : Subrepresentation (joint ρ σ))
    {L : Submodule ℂ V} (hl : L ≤ S.toSubmodule) (hf : Module.Finite ℂ L) (X : ι → g) :
    ∃ U : Subrepresentation ρ, Module.Finite ℂ U.toSubmodule ∧ U.toSubmodule ≤ S.toSubmodule ∧
      L ≤ U.toSubmodule ∧ ∀ i, ∀ v ∈ L, σ (X i) v ∈ U.toSubmodule := by
  let M := L ⊔ ⨆ i, L.map (σ (X i))
  have hm : M ≤ S.toSubmodule := by
    refine sup_le hl (iSup_le fun i ↦ ?_)
    rintro _ ⟨v,hv,rfl⟩
    exact S.apply_mem_toSubmodule (FreeMonoid.of (.inr (X i))) (hl hv)
  have hk (k : K) : S.toSubmodule ≤ S.toSubmodule.comap (ρ k) :=
    fun _ hv ↦ S.apply_mem_toSubmodule (FreeMonoid.of (.inl k)) hv
  obtain ⟨U,hu,hS,hf⟩ := finite_enlargement h.1.1 hk hm (by unfold M; infer_instance)
  refine ⟨U,hf,hS,le_sup_left.trans hu,fun i v hv ↦ hu ?_⟩
  exact Submodule.mem_sup_right
    ((le_iSup (fun i ↦ L.map (σ (X i))) i) (Submodule.mem_map_of_mem hv))

end Langlands.HarishChandra.Casimir
