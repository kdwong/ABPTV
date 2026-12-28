import LanglandsLean.RepresentationTheory.HarishChandra.HermitianForms.AdjointStableRepresentationDecomposition

/-!
# A finite spanning family of original irreducible summands

The original simple group-algebra submodules are retained with their
actual supremum equal to the original whole module. Their original
inclusions and smooth orbit actions are part of the conclusion.

`Representation.asModule` is the existing correspondence with modules
over the group algebra; `asModuleEquiv` gives the original ambient values.
Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open scoped MonoidAlgebra ContDiff Manifold

namespace Langlands.RealCoveringGroups

local instance (priority := 100) spanningRealModule (W : Type*) [AddCommGroup W] [Module ℂ W] :
    Module ℝ W := Module.restrictScalars ℝ ℂ W
local instance (priority := 100) spanningRealTower (W : Type*) [AddCommGroup W] [Module ℂ W] :
    IsScalarTower ℝ ℂ W := IsScalarTower.restrictScalars ℝ ℂ W

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- Retain a finite spanning set of the actual original simple summands,
together with their original inclusions and smooth irreducible actions.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_finite_spanning_smooth_irreducible_summands
    {E H G V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [Group G] [TopologicalSpace G] [ChartedSpace H G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ G V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hadj : ∀ g : G, ∃ h : G, (ρ g).adjoint = ρ h) :
    ∃ s : Finset (Submodule ℂ[G] ρ.asModule),
      sSup (s : Set (Submodule ℂ[G] ρ.asModule)) = ⊤ ∧
      ∀ P : s,
        let τ := Representation.ofModule' (k := ℂ) (G := G) P.val
        let j : P.val →ₗ[ℂ] V :=
          ρ.asModuleEquiv.toLinearMap.comp (P.val.subtype.restrictScalars ℂ)
        IsSimpleModule ℂ[G] P.val ∧ Representation.IsIrreducible τ ∧
          Function.Injective j ∧ (∀ g w, j (τ g w) = ρ g (j w)) ∧
          ∃ hP : Module.Finite ℂ P.val, IsSmoothFiniteRepresentation (I := I) hP τ := by
  classical
  let : Representation.IsSemisimpleRepresentation ρ :=
    isSemisimpleRepresentation_of_adjoint_range ρ hadj
  let : IsSemisimpleModule ℂ[G] ρ.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp
      inferInstance
  let : Module.Finite ℂ[G] ρ.asModule := Module.Finite.of_restrictScalars_finite ℂ ℂ[G] _
  obtain ⟨s, hind, htop, hsimple⟩ :=
    IsSemisimpleModule.exists_sSupIndep_sSup_simples_eq_top ℂ[G] ρ.asModule
  let (P : s) : IsSimpleModule ℂ[G] P.val := hsimple P.val P.property
  let : Finite s := WellFoundedGT.finite_of_iSupIndep ((sSupIndep_iff s).mp hind)
    (fun P ↦ (P.val.nontrivial_iff_ne_bot).mp
      (IsSimpleModule.nontrivial ℂ[G] P.val))
  let t := (Set.toFinite s).toFinset
  refine ⟨t, ?_, ?_⟩
  · simpa only [t, Set.Finite.coe_toFinset] using htop
  · intro P
    have hPmem : P.val ∈ s := by simpa only [t, Set.Finite.mem_toFinset] using P.property
    let : IsSimpleModule ℂ[G] P.val := hsimple P.val hPmem
    let τ := Representation.ofModule' (k := ℂ) (G := G) P.val
    let j : P.val →ₗ[ℂ] V :=
      ρ.asModuleEquiv.toLinearMap.comp (P.val.subtype.restrictScalars ℂ)
    have hj : Function.Injective j := ρ.asModuleEquiv.injective.comp P.val.subtype_injective
    have hinter (g : G) (w : P.val) : j (τ g w) = ρ g (j w) := by
      change ρ.asModuleEquiv ((MonoidAlgebra.of ℂ G g) • (w : ρ.asModule)) = _
      rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of]
      rfl
    let hfinite : Module.Finite ℂ P.val := Module.Finite.of_injective j hj
    exact ⟨inferInstance,
      isIrreducible_ofModule'_of_isSimpleModule P.val,
      hj, hinter, hfinite,
      isSmoothFiniteRepresentation_of_injective_intertwining hV hfinite ρ τ hρ j hj hinter⟩

end Langlands.RealCoveringGroups
