import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.Isotypic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Intertwining spaces for arbitrary finite rational types -/

noncomputable section

open Langlands.RealCoveringGroups Representation

namespace Langlands.HarishChandra

variable {K E : Type*} [Group K] [AddCommGroup E] [Module ℂ E]
  {G : ComplexAffineGroup K} {τ : Representation ℂ K E}

private theorem simple_source (ha : G.FiniteMultiplicities τ)
    {U : Type*} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
    {π : Representation ℂ K U} (hr : G.IsRational π) (hi : π.IsIrreducible) :
    Module.Finite ℂ (π.IntertwiningMap τ) := by
  let e := (Module.finBasis ℂ U).equivFun
  let μ : Representation ℂ K (Fin (Module.finrank ℂ U) → ℂ) :=
    e.conjRingEquiv.toMonoidHom.comp π
  let j : μ.IntertwiningMap π :=
    ⟨e.symm.toLinearMap, fun k ↦ LinearMap.ext fun v ↦ e.symm_apply_apply _⟩
  have hμ : G.IsRational μ := by
    refine ⟨fun x ↦ ⟨⊤, trivial, inferInstance⟩, fun x f ↦ ?_⟩
    exact hr.2 (e.symm x) (f.comp e.toLinearMap)
  have hi' : μ.IsIrreducible := by
    let a := IntertwiningMap.equivLinearMapAsModule _ _ j
    have hb : Function.Bijective a := e.symm.bijective
    exact (irreducible_iff_isSimpleModule_asModule _).mpr
      ((a.isSimpleModule_iff_of_bijective hb).mpr
        ((irreducible_iff_isSimpleModule_asModule _).mp hi))
  have := ha _ μ hμ hi'
  apply Module.Finite.of_injective ((IntertwiningMap.llcomp μ π τ).flip j)
  intro f g h
  exact DFunLike.ext _ _ fun v ↦ by
    obtain ⟨w, rfl⟩ := e.symm.surjective v
    exact DFunLike.congr_fun h w

/-- Finite multiplicity of simple rational types gives a finite-dimensional
space of maps from every finite-dimensional rational representation.

Blueprint: harish_chandra.finite_multiplicity
-/
theorem finite_intertwining (hG : G.IsReductive) (ha : G.FiniteMultiplicities τ)
    {U : Type*} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
    {π : Representation ℂ K U} (hr : G.IsRational π) :
    Module.Finite ℂ (π.IntertwiningMap τ) := by
  induction hn : Module.finrank ℂ U using Nat.strong_induction_on generalizing U with
  | h n ih =>
    by_cases h : ∃ S : Subrepresentation π, S ≠ ⊥ ∧ S ≠ ⊤
    · obtain ⟨S, hs, ht⟩ := h
      have := hr.semisimple hG
      obtain ⟨T, hc⟩ := exists_isCompl S
      have hT : T ≠ ⊤ := by
        intro h
        exact hs (disjoint_top.mp (h ▸ hc.disjoint))
      have hf (A : Subrepresentation π) (hA : A ≠ ⊤) :
          Module.Finite ℂ (A.toRepresentation.IntertwiningMap τ) := by
        have hl : Module.finrank ℂ A.toSubmodule < n := by
          rw [← hn]
          have hne : A.toSubmodule ≠ ⊤ := fun he ↦ hA (Subrepresentation.toSubmodule_injective he)
          simpa using Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
        have hr' : G.IsRational A.toRepresentation :=
          hr.in_coordinates A (LinearEquiv.refl ℂ A.toSubmodule)
        exact ih _ hl hr' rfl
      have := hf S ht
      have := hf T hT
      let i (A : Subrepresentation π) : A.toRepresentation.IntertwiningMap π :=
        ⟨A.toSubmodule.subtype, fun _ ↦ rfl⟩
      let a (A : Subrepresentation π) :=
        (IntertwiningMap.llcomp A.toRepresentation π τ).flip (i A)
      apply Module.Finite.of_injective ((a S).prod (a T))
      intro f g hfg
      refine DFunLike.ext _ _ fun x ↦ ?_
      have hx : x ∈ S.toSubmodule ⊔ T.toSubmodule :=
        (show x ∈ S ⊔ T from hc.sup_eq_top.symm ▸ Submodule.mem_top)
      obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
      rw [map_add, map_add]
      exact congrArg₂ (· + ·)
        (show f v = g v from DFunLike.congr_fun (congrArg Prod.fst hfg) ⟨v, hv⟩)
        (show f w = g w from DFunLike.congr_fun (congrArg Prod.snd hfg) ⟨w, hw⟩)
    rcases subsingleton_or_nontrivial U with hu | hu
    · have : Subsingleton (π.IntertwiningMap τ) := ⟨fun f g ↦ DFunLike.ext _ _ fun u ↦ by
        rw [Subsingleton.elim u 0, map_zero, map_zero]⟩
      infer_instance
    · have : Nontrivial (Subrepresentation π) := by
        obtain ⟨x, hx⟩ := exists_ne (0 : U)
        exact ⟨⟨⊥, ⊤, fun e ↦ hx (show x ∈ (⊥ : Subrepresentation π) from
          e.symm ▸ Submodule.mem_top)⟩⟩
      apply simple_source ha hr
      constructor
      intro S
      exact or_iff_not_imp_left.mpr fun hs ↦ Classical.byContradiction fun ht ↦ h ⟨S, hs, ht⟩

/-- In a fixed compact realization the images of each vector under all
compact intertwiners lie in one finite-dimensional space.

Blueprint: harish_chandra.finite_multiplicity
-/
theorem finite_images (hG : G.IsReductive) (ha : G.FiniteMultiplicities τ)
    {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ K V}
    (hr : G.IsRational ρ) (v : V) :
    ∃ S : Submodule ℂ E, Module.Finite ℂ S ∧ ∀ A : ρ.IntertwiningMap τ, A v ∈ S := by
  obtain ⟨U, hv, hU⟩ := hr.1 v
  have h : G.IsRational U.toRepresentation :=
    hr.in_coordinates U (LinearEquiv.refl ℂ U.toSubmodule)
  have := finite_intertwining hG ha h
  let ev := (IntertwiningMap.toLinearMapl U.toRepresentation τ).flip ⟨v, hv⟩
  let i : U.toRepresentation.IntertwiningMap ρ :=
    ⟨U.toSubmodule.subtype, fun _ ↦ rfl⟩
  exact ⟨LinearMap.range ev, inferInstance, fun A ↦ ⟨A.comp i, rfl⟩⟩

end Langlands.HarishChandra
