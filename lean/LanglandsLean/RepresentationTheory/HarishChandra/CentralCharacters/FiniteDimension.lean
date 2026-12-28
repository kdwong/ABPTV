import LanglandsLean.RepresentationTheory.HarishChandra.CentralCharacters.GroupCentralCharacter
import Mathlib.RepresentationTheory.FiniteIndex

/-! # Finite-dimensionality for a finite central quotient -/

namespace Langlands.RealCoveringGroups

open scoped MonoidAlgebra

/-- An irreducible complex representation of a finite group is finite-dimensional. -/
theorem finite_dimensional_of_irreducible {E V : Type*} [Group E] [Finite E]
    [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ E V)
    [Representation.IsIrreducible σ] : FiniteDimensional ℂ V := by
  have : Nontrivial σ.asModule := IsSimpleModule.nontrivial ℂ[E] σ.asModule
  obtain ⟨m, hm⟩ := exists_ne (0 : σ.asModule)
  have : FiniteDimensional ℂ σ.asModule :=
    FiniteDimensional.of_surjective
      ((LinearMap.toSpanSingleton ℂ[E] σ.asModule m).restrictScalars ℂ)
      (IsSimpleModule.toSpanSingleton_surjective ℂ[E] hm)
  exact Module.Finite.equiv σ.asModuleEquiv

/-- An irreducible representation with central character is finite-dimensional
when the center has finite index. The orbit of a nonzero vector is spanned by
its translates by representatives of the quotient by the center. -/
theorem finiteDimensional_of_irreducible_of_central_character
    {E V : Type*} [Group E] [(Subgroup.center E).FiniteIndex]
    [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ E V)
    [Representation.IsIrreducible σ] {χ : Subgroup.center E →* ℂˣ}
    (hχ : HasCentralCharacter σ χ) : FiniteDimensional ℂ V := by
  classical
  have : Nontrivial σ.asModule := IsSimpleModule.nontrivial ℂ[E] σ.asModule
  obtain ⟨v, hv⟩ := exists_ne (0 : σ.asModule)
  let Q := E ⧸ Subgroup.center E
  have hQ : ∀ q : Q, ∃ g : E, (g : Q) = q := QuotientGroup.mk_surjective
  choose s hs using hQ
  let w := σ.asModuleEquiv v
  let L : Submodule ℂ V := Submodule.span ℂ (Set.range fun q : Q ↦ σ (s q) w)
  have hmem (g : E) : σ g w ∈ L := by
    let z : Subgroup.center E := ⟨(s (g : Q))⁻¹ * g, QuotientGroup.eq.mp (hs _)⟩
    have hg : s (g : Q) * (z : E) = g := by simp [z]
    rw [← hg, map_mul, Module.End.mul_apply, hχ z, map_smul]
    exact L.smul_mem _ (Submodule.subset_span ⟨(g : Q), rfl⟩)
  have hspan (a : ℂ[E]) : σ.asAlgebraHom a w ∈ L := by
    induction a using MonoidAlgebra.induction_linear with
    | zero => simpa only [map_zero, LinearMap.zero_apply] using L.zero_mem
    | add a b ha hb => rw [map_add, LinearMap.add_apply]; exact L.add_mem ha hb
    | single g c =>
      rw [Representation.asAlgebraHom_single, LinearMap.smul_apply]
      exact L.smul_mem c (hmem g)
  have hL : L = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨a, ha⟩ := IsSimpleModule.toSpanSingleton_surjective ℂ[E] hv
      (σ.asModuleEquiv.symm x)
    change a • v = σ.asModuleEquiv.symm x at ha
    have hax := congrArg σ.asModuleEquiv ha
    rw [Representation.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply] at hax
    exact hax ▸ hspan a
  have : FiniteDimensional ℂ L := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  exact FiniteDimensional.of_surjective L.subtype
    (fun x ↦ ⟨⟨x, hL.symm ▸ Submodule.mem_top⟩, rfl⟩)

end Langlands.RealCoveringGroups
