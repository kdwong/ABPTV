import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.FiniteSubrepresentationDifferential
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.RepresentationTheory.Semisimple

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

end Langlands.RealCoveringGroups
