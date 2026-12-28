import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.FiniteProjection
import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.CompressedDensity

/-! # Central compact projections on finite-dimensional families -/

noncomputable section

open Langlands.RealCoveringGroups Representation Module

namespace Langlands.HarishChandra

variable {K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ K V} (hs : IsSemisimpleRepresentation ρ)
  {P : End ℂ V} (hc : ∀ (T : ρ.IntertwiningMap ρ) x, T (P x) = P (T x))

include hs hc

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- The double commutant acts on each finite-dimensional space through the group algebra.

Blueprint: harish_chandra.central_translate
-/
theorem central_translate (U : Submodule ℂ V) [Module.Finite ℂ U] :
    ∃ r : MonoidAlgebra ℂ K, ∀ x ∈ U, P x = ρ.asAlgebraHom r x := by
  classical
  have := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp hs
  let A : End (End (MonoidAlgebra ℂ K) ρ.asModule) ρ.asModule :=
    { toFun := fun v ↦ ρ.asModuleEquiv.symm (P (ρ.asModuleEquiv v))
      map_add' := fun x y ↦ by simp only [map_add]
      map_smul' := fun a v ↦ (hc ((IntertwiningMap.equivLinearMapAsModule ρ ρ).symm a)
        (ρ.asModuleEquiv v)).symm }
  obtain ⟨s,hs⟩ := Module.Finite.iff_fg.mp (inferInstance : Module.Finite ℂ U)
  obtain ⟨r,hr⟩ := jacobson_density A (s.image ρ.asModuleEquiv.symm)
  refine ⟨r,fun x hx ↦ LinearMap.eqOn_span (s := (s : Set V)) ?_ (hs.symm ▸ hx)⟩
  intro u hu
  have eq := congrArg ρ.asModuleEquiv (hr _ (Finset.mem_image_of_mem _ hu))
  rw [ρ.asModuleEquiv_map_smul,ρ.asModuleEquiv.apply_symm_apply] at eq
  exact eq

/-- A translated family stays in any subspace containing all its translates.

Blueprint: harish_chandra.central_translate
-/
theorem central_translate_span {ι : Type*} (x : ι → V) (U : Submodule ℂ V)
    [Module.Finite ℂ U] (hU : ∀ i, x i ∈ U)
    (W : Submodule ℂ (ι → V)) (hw : ∀ k, (fun i ↦ ρ k (x i)) ∈ W) :
    (fun i ↦ P (x i)) ∈ W := by
  obtain ⟨r,hr⟩ := central_translate hs hc U
  rw [show (fun i ↦ P (x i)) = (fun i ↦ ρ.asAlgebraHom r (x i)) from
    funext fun i ↦ hr _ (hU i)]
  clear hr
  induction r using MonoidAlgebra.induction_linear with
  | zero =>
    rw [map_zero]
    exact W.zero_mem
  | add a b ha hb =>
    rw [map_add]
    exact W.add_mem ha hb
  | single m c =>
    rw [asAlgebraHom_single]
    exact W.smul_mem c (hw m)

end Langlands.HarishChandra
