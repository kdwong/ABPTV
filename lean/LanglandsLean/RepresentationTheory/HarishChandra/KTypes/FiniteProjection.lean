import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.Isotypic
import Mathlib.RingTheory.Finiteness.Lattice

/-! # Central projections of finite rank for the compact action -/

noncomputable section

open Langlands.RealCoveringGroups Representation
open scoped Classical

namespace Langlands.HarishChandra

variable {K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  {G : ComplexAffineGroup K} {ρ : Representation ℂ K V}

local notation "R" => MonoidAlgebra ℂ K

private theorem invariant_sum (s : Set (components ρ)) :
    (⨆ c ∈ s, c.val).IsFullyInvariant := by
  refine fun f ↦ iSup₂_le fun c hc ↦ ?_
  exact ((Submodule.IsFullyInvariant.of_mem_isotypicComponents c.property) f).trans
    (Submodule.comap_mono (le_iSup₂_of_le c hc le_rfl))

set_option maxHeartbeats 280000 in
/-- A finite sum of isotypic components containing two prescribed
vectors, with projection central in the algebra of compact endomorphisms.

Blueprint: harish_chandra.finite_projection
-/
theorem finite_projection (hG : G.IsReductive) (h : G.IsRational ρ)
    (ha : G.FiniteMultiplicities ρ) (v w : V) :
    ∃ U : Subrepresentation ρ, Module.Finite ℂ U.toSubmodule ∧ v ∈ U ∧ w ∈ U ∧
      ∃ p : ρ.IntertwiningMap U.toRepresentation, (∀ x : U.toSubmodule, p x.val = x) ∧
        ∀ (T : ρ.IntertwiningMap ρ) x, T (p x).val = (p (T x)).val := by
  have := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp (h.semisimple hG)
  have ind : iSupIndep (fun c : components ρ ↦ c.val) :=
    (sSupIndep_iff _).mp (sSupIndep_isotypicComponents _ _)
  have ht : (⨆ c : components ρ, c.val) = ⊤ := by
    rw [← sSup_eq_iSup']
    exact sSup_isotypicComponents _ _
  have cover (x : V) : ρ.asModuleEquiv.symm x ∈ ⨆ c : components ρ, c.val := ht.symm ▸ Submodule.mem_top
  obtain ⟨a, hv⟩ := Submodule.mem_iSup_iff_exists_finset.mp (cover v)
  obtain ⟨b, hw⟩ := Submodule.mem_iSup_iff_exists_finset.mp (cover w)
  let s : Set (components ρ) := ↑(a ∪ b)
  let S := ⨆ c ∈ s, c.val
  let B := ⨆ c ∈ sᶜ, c.val
  have hs : s.Finite := Finset.finite_toSet _
  have hc : IsCompl S B := by
    refine ⟨ind.disjoint_biSup_biSup' disjoint_compl_right hs, codisjoint_iff.mpr ?_⟩
    exact (iSup_split (fun c : components ρ ↦ c.val) (· ∈ s)).symm.trans ht
  have hS : Module.Finite ℂ (S.restrictScalars ℂ) := by
    let N := fun c : s ↦ c.val.val
    have he : (⨆ c : s, N c) = S := iSup_subtype (f := N)
    let _ := hs.fintype
    have (c : s) : Module.Finite ℂ ((N c).restrictScalars ℂ) := finite_component h ha c.val
    rw [← he, Submodule.restrictScalars_iSup]
    infer_instance
  let U := Subrepresentation.ofSubmodule' S
  refine ⟨U, hS, ?_, ?_, ?_⟩
  · exact (iSup₂_le fun i hi ↦ le_iSup₂_of_le i
      (show i ∈ s from Finset.mem_union_left _ hi) le_rfl : (⨆ i ∈ a, i.val) ≤ S) hv
  · exact (iSup₂_le fun i hi ↦ le_iSup₂_of_le i
      (show i ∈ s from Finset.mem_union_right _ hi) le_rfl : (⨆ i ∈ b, i.val) ≤ S) hw
  let p := S.projectionOnto B hc
  let q : ρ.IntertwiningMap ρ := (IntertwiningMap.equivLinearMapAsModule _ _).symm
    (S.subtype.comp p)
  let r : ρ.IntertwiningMap U.toRepresentation :=
    ⟨q.toLinearMap.codRestrict U.toSubmodule (fun x ↦ (p (ρ.asModuleEquiv.symm x)).property),
      fun k ↦ LinearMap.ext fun x ↦ Subtype.ext (q.isIntertwining _ _ k x)⟩
  refine ⟨r, fun x ↦ Submodule.projectionOnto_apply_left hc ⟨_, x.property⟩, ?_⟩
  intro T x
  let f := IntertwiningMap.equivLinearMapAsModule _ _ T
  change f (p (ρ.asModuleEquiv.symm x)).val = (p (f (ρ.asModuleEquiv.symm x))).val
  have hx : ρ.asModuleEquiv.symm x ∈ S ⊔ B := hc.sup_eq_top.symm ▸ Submodule.mem_top
  obtain ⟨y, hy, z, hz, he⟩ := Submodule.mem_sup.mp hx
  have hp (u v : ρ.asModule) (hu : u ∈ S) (hv : v ∈ B) : (p (u+v)).val = u := by
    rw [map_add, show p u = ⟨_, hu⟩ from Submodule.projectionOnto_apply_left hc ⟨_, hu⟩,
      show p v = 0 from Submodule.projectionOnto_apply_right hc ⟨_, hv⟩, add_zero]
  rw [← he, hp _ _ hy hz, map_add, hp _ _ (invariant_sum s f hy) (invariant_sum sᶜ f hz)]

end Langlands.HarishChandra
