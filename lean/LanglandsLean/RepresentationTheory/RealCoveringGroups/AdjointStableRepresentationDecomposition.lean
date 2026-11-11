import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteSubrepresentationDifferential
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.RepresentationTheory.Semisimple
import Mathlib.RepresentationTheory.Irreducible

/-!
# Original irreducible summands of an adjoint-stable representation

The orthogonal complements are original invariant subspaces. The
finite decomposition uses the standard representation-to-group-algebra
module correspondence. `Representation.asModule` is used only for that
existing correspondence, and its existing linear equivalence returns
the original ambient values of every summand inclusion.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open scoped InnerProductSpace MonoidAlgebra ContDiff Manifold

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
theorem isIrreducible_ofModule'_of_isSimpleModule
    {k G : Type*} [Field k] [Monoid G] (M : Type*) [AddCommGroup M]
    [Module k M] [Module k[G] M] [IsScalarTower k k[G] M]
    [IsSimpleModule k[G] M] :
    Representation.IsIrreducible (Representation.ofModule' (k := k) (G := G) M) := by
  let τ := Representation.ofModule' (k := k) (G := G) M
  have hAlg : τ.asAlgebraHom = Algebra.lsmul k k M := by
    change MonoidAlgebra.lift k (Module.End k M) G
      ((MonoidAlgebra.lift k (Module.End k M) G).symm (Algebra.lsmul k k M)) = _
    exact (MonoidAlgebra.lift k (Module.End k M) G).apply_symm_apply _
  let e : τ.asModule ≃ₗ[k[G]] M := {
    τ.asModuleEquiv.toAddEquiv with
    map_smul' := by
      intro r x
      calc
        τ.asModuleEquiv (r • x) = τ.asAlgebraHom r (τ.asModuleEquiv x) :=
          Representation.asModuleEquiv_map_smul τ r x
        _ = (Algebra.lsmul k k M) r (τ.asModuleEquiv x) :=
          congrArg (fun f : k[G] →ₐ[k] Module.End k M ↦ f r (τ.asModuleEquiv x)) hAlg
        _ = r • τ.asModuleEquiv x := rfl }
  apply (Representation.irreducible_iff_isSimpleModule_asModule τ).mpr
  exact e.isSimpleModule_iff.mpr inferInstance

set_option backward.isDefEq.respectTransparency false in
/-- An adjoint-stable original group-action range makes every ordinary
orthogonal complement invariant, hence the original representation is
semisimple.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem isSemisimpleRepresentation_of_adjoint_range
    {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
    (hadj : ∀ g : G, ∃ h : G, (ρ g).adjoint = ρ h) :
    Representation.IsSemisimpleRepresentation ρ := by
  let : CompleteSpace V := FiniteDimensional.complete ℂ V
  constructor
  intro P
  let Q : Subrepresentation ρ := {
    toSubmodule := P.toSubmoduleᗮ
    apply_mem_toSubmodule := fun g v hv ↦ by
      obtain ⟨h, hh⟩ := hadj g
      apply (P.toSubmodule.mem_orthogonal _).mpr
      intro u hu
      rw [← LinearMap.adjoint_inner_left (ρ g) v u, hh]
      exact (P.toSubmodule.mem_orthogonal v).mp hv _ (P.apply_mem_toSubmodule h hu) }
  refine ⟨Q, ?_⟩
  have hcomp := P.toSubmodule.isCompl_orthogonal
  constructor
  · apply disjoint_iff.mpr
    apply Subrepresentation.toSubmodule_injective
    exact hcomp.inf_eq_bot
  · apply codisjoint_iff.mpr
    apply Subrepresentation.toSubmodule_injective
    exact hcomp.sup_eq_top

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The original adjoint-stable smooth representation has a finite
decomposition into actual simple group-algebra submodules, whose original
subrepresentation actions are smooth and have their original inclusions.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_smooth_irreducible_decomposition_of_adjoint_range
    {E H G V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [Group G] [TopologicalSpace G] [ChartedSpace H G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ G V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hadj : ∀ g : G, ∃ h : G, (ρ g).adjoint = ρ h) :
    ∃ (m : ℕ) (S : Fin m → Submodule ℂ[G] ρ.asModule)
      (e : ρ.asModule ≃ₗ[ℂ[G]] Π₀ i : Fin m, S i),
      (∀ i, IsSimpleModule ℂ[G] (S i)) ∧
      ∀ i : Fin m,
        let τ := Representation.ofModule' (k := ℂ) (G := G) (S i)
        let j : S i →ₗ[ℂ] V :=
          ρ.asModuleEquiv.toLinearMap.comp ((S i).subtype.restrictScalars ℂ)
        Representation.IsIrreducible τ ∧ Function.Injective j ∧
        (∀ g w, j (τ g w) = ρ g (j w)) ∧
        ∃ hS : Module.Finite ℂ (S i), IsSmoothFiniteRepresentation (I := I) hS τ := by
  let : Representation.IsSemisimpleRepresentation ρ :=
    isSemisimpleRepresentation_of_adjoint_range ρ hadj
  let : IsSemisimpleModule ℂ[G] ρ.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp
      inferInstance
  let : Module.Finite ℂ[G] ρ.asModule := Module.Finite.of_restrictScalars_finite ℂ ℂ[G] _
  obtain ⟨m, S, e, hS⟩ :=
    IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp ℂ[G] ρ.asModule
  refine ⟨m, S, e, hS, ?_⟩
  intro i
  let : IsSimpleModule ℂ[G] (S i) := hS i
  let τ := Representation.ofModule' (k := ℂ) (G := G) (S i)
  let j : S i →ₗ[ℂ] V :=
    ρ.asModuleEquiv.toLinearMap.comp ((S i).subtype.restrictScalars ℂ)
  have hj : Function.Injective j := ρ.asModuleEquiv.injective.comp (S i).subtype_injective
  have hτ : Representation.IsIrreducible τ :=
    isIrreducible_ofModule'_of_isSimpleModule (S i)
  have hinter (g : G) (w : S i) : j (τ g w) = ρ g (j w) := by
    change ρ.asModuleEquiv ((MonoidAlgebra.of ℂ G g) • (w : ρ.asModule)) = _
    rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of]
    rfl
  let hfinite : Module.Finite ℂ (S i) := Module.Finite.of_injective j hj
  exact ⟨hτ, hj, hinter, hfinite,
    isSmoothFiniteRepresentation_of_injective_intertwining hV hfinite ρ τ hρ j hj hinter⟩

end Langlands.RealCoveringGroups
