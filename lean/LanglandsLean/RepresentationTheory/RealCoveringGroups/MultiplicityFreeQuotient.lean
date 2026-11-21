import LanglandsLean.RepresentationTheory.RealCoveringGroups.MultiplicityFreeEmbedding
import Mathlib.LinearAlgebra.Projection

/-! # Irreducible occurrences in quotients of semisimple representations -/

noncomputable section

open Representation
open scoped MonoidAlgebra

namespace Langlands.RealCoveringGroups

section Quotient

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V}

/-- The quotient action on the quotient by an invariant subspace. -/
def subrepresentationQuotient (S : Subrepresentation ρ) :
    Representation k G (V ⧸ S.toSubmodule) :=
  ρ.quotient S.toSubmodule (fun g _ hx ↦ S.apply_mem_toSubmodule g hx)

/-- The equivariant projection to the quotient by an invariant subspace. -/
def subrepresentationQuotientMap (S : Subrepresentation ρ) :
    ρ.IntertwiningMap (subrepresentationQuotient S) :=
  ⟨S.toSubmodule.mkQ, fun _ ↦ by ext; rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- An invariant complement gives an equivariant section of the quotient map. -/
theorem exists_subrepresentationQuotient_section (S : Subrepresentation ρ)
    (hρ : IsSemisimpleRepresentation ρ) :
    ∃ s : (subrepresentationQuotient S).IntertwiningMap ρ,
      ∀ x, subrepresentationQuotientMap S (s x) = x := by
  let := hρ
  obtain ⟨T, hT⟩ := exists_isCompl S
  have hST : IsCompl S.toSubmodule T.toSubmodule :=
    ⟨disjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hT.inf_eq_bot),
      codisjoint_iff.mpr (congrArg Subrepresentation.toSubmodule hT.sup_eq_top)⟩
  let i : T.toRepresentation.IntertwiningMap ρ := ⟨T.toSubmodule.subtype, fun _ ↦ by ext; rfl⟩
  let f := (subrepresentationQuotientMap S).comp i
  have hf : Function.Bijective f := (S.toSubmodule.quotientEquivOfIsCompl T.toSubmodule hST).symm.bijective
  let e := f.ofBijective hf
  exact ⟨i.comp e.symm.toIntertwiningMap, e.apply_symm_apply⟩

end Quotient

set_option backward.isDefEq.respectTransparency false in
/-- An irreducible type absent from the included representation survives
under the quotient projection of any ambient embedding. -/
theorem injective_quotient_range_comp_of_absent
    {k G V W X : Type*} [Field k] [Group G]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [AddCommGroup X] [Module k X]
    {ρ : Representation k G V} {σ : Representation k G W}
    {τ : Representation k G X} [IsIrreducible τ]
    (e : ρ.IntertwiningMap σ) (he : Function.Injective e)
    (f : τ.IntertwiningMap σ) (hf : Function.Injective f)
    (ha : ¬ ∃ a : τ.IntertwiningMap ρ, Function.Injective a) :
    Function.Injective ((subrepresentationQuotientMap e.range).comp f) := by
  let π := subrepresentationQuotientMap e.range
  refine (IsIrreducible.injective_or_eq_zero _).resolve_right ?_
  intro h
  have hmem (x : X) : f x ∈ e.range.toSubmodule := by
    rw [← e.range.toSubmodule.ker_mkQ]
    exact LinearMap.mem_ker.mpr (show π (f x) = 0 from DFunLike.congr_fun h x)
  let E : ρ.IntertwiningMap e.range.toRepresentation :=
    ⟨e.toLinearMap.codRestrict _ (fun v ↦ ⟨v, rfl⟩), fun k ↦ LinearMap.ext fun v ↦
      Subtype.ext (e.isIntertwining _ _ k v)⟩
  have hE : Function.Bijective E := ⟨fun _ _ h ↦ he (congrArg Subtype.val h), fun ⟨w, v, hv⟩ ↦
    ⟨v, Subtype.ext hv⟩⟩
  let i : τ.IntertwiningMap e.range.toRepresentation :=
    ⟨f.toLinearMap.codRestrict _ hmem, fun k ↦ LinearMap.ext fun x ↦
      Subtype.ext (f.isIntertwining _ _ k x)⟩
  exact ha ⟨(E.ofBijective hE).symm.toIntertwiningMap.comp i,
    (E.ofBijective hE).symm.injective.comp (fun _ _ h ↦ hf (congrArg Subtype.val h))⟩

set_option backward.isDefEq.respectTransparency false in
/-- If the intertwiners of an irreducible type into a semisimple representation
are proportional, the type survives the quotient precisely when it is absent
from the subrepresentation divided out.

Blueprint: unitary_shimura.multiplicity_free_quotient
-/
theorem exists_injective_intertwiningMap_quotient_range_iff
    {k G V W X : Type*} [Field k] [Group G]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [AddCommGroup X] [Module k X]
    {ρ : Representation k G V} {σ : Representation k G W}
    (τ : Representation k G X) [IsIrreducible τ]
    (hσ : IsSemisimpleRepresentation σ) (e : ρ.IntertwiningMap σ) (he : Function.Injective e)
    (hprop : ∀ a : τ.IntertwiningMap σ, Function.Injective a →
      ∀ b : τ.IntertwiningMap σ, ∃ c : k, b = c • a) :
    (∃ g : τ.IntertwiningMap (subrepresentationQuotient e.range), Function.Injective g) ↔
      (∃ f : τ.IntertwiningMap σ, Function.Injective f) ∧
      ¬ (∃ a : τ.IntertwiningMap ρ, Function.Injective a) := by
  let π := subrepresentationQuotientMap e.range
  have hπ (v : V) : π (e v) = 0 := by
    apply (LinearMap.mem_ker (f := e.range.toSubmodule.mkQ)).mp
    rw [Submodule.ker_mkQ]
    exact ⟨v, rfl⟩
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨s, hs⟩ := exists_subrepresentationQuotient_section e.range hσ
    let f := s.comp g
    have hf (x : X) : π (f x) = g x := hs (g x)
    refine ⟨⟨f, fun _ _ h ↦ hg ((hf _).symm.trans ((congrArg π h).trans (hf _)))⟩, ?_⟩
    rintro ⟨a, ha⟩
    obtain ⟨c, hc⟩ := hprop (e.comp a) (he.comp ha) f
    let : Nontrivial τ.asModule := IsSimpleModule.nontrivial k[G] τ.asModule
    let : Nontrivial X := τ.asModuleEquiv.symm.toEquiv.nontrivial
    obtain ⟨x, hx⟩ := exists_ne (0 : X)
    have hz : g x = 0 := by
      rw [← hf, show f x = c • e (a x) from DFunLike.congr_fun hc x, map_smul, hπ, smul_zero]
    exact hx (hg (hz.trans (map_zero g).symm))
  · rintro ⟨⟨f, hf⟩, ha⟩
    exact ⟨π.comp f, injective_quotient_range_comp_of_absent e he f hf ha⟩

set_option backward.isDefEq.respectTransparency false in
/-- In a semisimple source, range containment can be proved on each
irreducible subrepresentation.

Blueprint: unitary_shimura.multiplicity_free_quotient
-/
theorem intertwiningMap_range_le_of_on_irreducibles
    {k G V W : Type*} [Field k] [Group G]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {ρ : Representation k G V} {σ : Representation k G W}
    (hρ : IsSemisimpleRepresentation ρ) (a b : ρ.IntertwiningMap σ)
    (h : ∀ S : Subrepresentation ρ, IsIrreducible S.toRepresentation →
      ∀ v ∈ S, b v ∈ a.range) : b.range ≤ a.range := by
  let : IsSemisimpleModule k[G] ρ.asModule :=
    (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp hρ
  let Q := subrepresentationQuotient a.range
  let F := IntertwiningMap.equivLinearMapAsModule ρ Q ((subrepresentationQuotientMap a.range).comp b)
  have ht : (⊤ : Submodule k[G] ρ.asModule) ≤ LinearMap.ker F := by
    rw [← IsSemisimpleModule.sSup_simples_eq_top k[G] ρ.asModule]
    refine sSup_le fun P hP x hx ↦ ?_
    let : IsSimpleModule k[G] P := hP
    let S := Subrepresentation.ofSubmodule' P
    have hS : IsIrreducible S.toRepresentation := (irreducible_iff_isSimpleModule_asModule _).mpr
      (IsSimpleModule.congr (subrepresentationOfSubmoduleModuleEquiv ρ P))
    have hm : b x ∈ a.range.toSubmodule := h S hS x hx
    apply LinearMap.mem_ker.mpr
    change a.range.toSubmodule.mkQ (b x) = 0
    apply LinearMap.mem_ker.mp
    rwa [Submodule.ker_mkQ]
  rintro _ ⟨v, rfl⟩
  have hv : (v : ρ.asModule) ∈ LinearMap.ker F := ht Submodule.mem_top
  have hv' : b v ∈ LinearMap.ker a.range.toSubmodule.mkQ :=
    LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp hv)
  rw [Submodule.ker_mkQ] at hv'
  exact hv'

end Langlands.RealCoveringGroups
