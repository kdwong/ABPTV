import LanglandsLean.RepresentationTheory.HarishChandra.Modules.Admissible
import Mathlib.RingTheory.SimpleModule.Isotypic

/-! # Decomposition into rational isotypic components -/

noncomputable section

open Langlands.RealCoveringGroups Representation
open scoped Classical TensorProduct

namespace Langlands.HarishChandra

variable {K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  {G : ComplexAffineGroup K} {ρ : Representation ℂ K V}

local notation "R" => MonoidAlgebra ℂ K

/-- The distinct nonzero isotypic components for the action of the full group. -/
abbrev components (ρ : Representation ℂ K V) := isotypicComponents R ρ.asModule

/-- Every rational module of a reductive group is the internal direct sum
of its isotypic components. This is a direct sum over the group algebra.

Blueprint: harish_chandra.isotypic
-/
theorem isotypic_decomposition (hG : G.IsReductive) (h : G.IsRational ρ) :
    DirectSum.IsInternal (fun S : components ρ ↦ S.val) := by
  have := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp (h.semisimple hG)
  exact (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨(sSupIndep_iff _).mp (sSupIndep_isotypicComponents _ _),
      by rw [← sSup_eq_iSup']; exact sSup_isotypicComponents _ _⟩

/-- Every simple constituent is the group algebra module of a rational
finite-dimensional representation on a small vector space. -/
theorem simple_rational_type (h : G.IsRational ρ)
    (S : Submodule R ρ.asModule) [hs : IsSimpleModule R S] :
    ∃ (n : ℕ) (τ : Representation ℂ K (Fin n → ℂ)),
      G.IsRational τ ∧ τ.IsIrreducible ∧ Nonempty (τ.asModule ≃ₗ[R] S) := by
  have := IsSimpleModule.nontrivial R S
  obtain ⟨x, hx⟩ := exists_ne (0 : S)
  obtain ⟨T, ht, hT⟩ := h.1 x.val
  have le : S ≤ T.asSubmodule := by
    by_contra hn
    have e := (isSimpleModule_iff_isAtom.mp hs).2 _ (inf_lt_left.mpr hn)
    have hmem : x.val ∈ S ⊓ T.asSubmodule := ⟨x.property, ht⟩
    rw [e, Submodule.mem_bot] at hmem
    exact hx (Subtype.ext hmem)
  let U := Subrepresentation.ofSubmodule' S
  have : Module.Finite ℂ U.toSubmodule := Module.Finite.of_injective
    (Submodule.inclusion (show U.toSubmodule ≤ T.toSubmodule from le))
    (Submodule.inclusion_injective _)
  let e := (Module.finBasis ℂ U.toSubmodule).equivFun
  let τ : Representation ℂ K (Fin (Module.finrank ℂ U.toSubmodule) → ℂ) := e.conjRingEquiv.toMonoidHom.comp U.toRepresentation
  have hτ := h.in_coordinates U e
  let j : τ.IntertwiningMap ρ :=
    ⟨U.toSubmodule.subtype.comp e.symm.toLinearMap, fun k ↦ LinearMap.ext fun v ↦ by
      change (e.symm (e (U.toRepresentation k (e.symm v)))).val = _
      rw [e.symm_apply_apply]
      rfl⟩
  let f := (IntertwiningMap.equivLinearMapAsModule _ _ j).codRestrict S
    (fun v ↦ (e.symm v).property)
  have hf : Function.Bijective f := by
    constructor
    · exact fun v w hw ↦ e.symm.injective (Subtype.ext (congrArg Subtype.val hw))
    · intro v
      let w : U.toSubmodule := ⟨v.val, v.property⟩
      exact ⟨e w, Subtype.ext (congrArg Subtype.val (e.symm_apply_apply w))⟩
  exact ⟨_, τ, hτ, (irreducible_iff_isSimpleModule_asModule τ).mpr
    ((f.isSimpleModule_iff_of_bijective hf).mpr hs), ⟨LinearEquiv.ofBijective f hf⟩⟩

/-- In an admissible module each isotypic component is finite dimensional.
It is spanned by evaluations of the multiplicity space on the simple type.

Blueprint: harish_chandra.isotypic
-/
theorem finite_component (h : G.IsRational ρ) (ha : G.FiniteMultiplicities ρ)
    (c : components ρ) : Module.Finite ℂ (c.val.restrictScalars ℂ) := by
  obtain ⟨C, S, hs, rfl⟩ := c
  obtain ⟨n, τ, ht, hi, ⟨e⟩⟩ := simple_rational_type h S
  have := ha _ τ ht hi
  let E := ρ.asModuleEquiv.symm.toLinearMap.comp (TensorProduct.lift (IntertwiningMap.toLinearMapl τ ρ))
  let M := (isotypicComponent R ρ.asModule S).restrictScalars ℂ
  have le : M ≤ LinearMap.range E := by
    unfold M isotypicComponent
    rw [Submodule.restrictScalars_sSup]
    apply sSup_le
    rintro _ ⟨T, ⟨f⟩, rfl⟩ x hx
    let u := e.trans f.symm
    let a := (IntertwiningMap.equivLinearMapAsModule τ ρ).symm
      (T.subtype.comp u.toLinearMap)
    let v : T := ⟨x, hx⟩
    exact ⟨a ⊗ₜ[ℂ] τ.asModuleEquiv (u.symm v), congrArg Subtype.val (u.apply_symm_apply v)⟩
  exact Module.Finite.of_injective (Submodule.inclusion le) (Submodule.inclusion_injective le)

end Langlands.HarishChandra

