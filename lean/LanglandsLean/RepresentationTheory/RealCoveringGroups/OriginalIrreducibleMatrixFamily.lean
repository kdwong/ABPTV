import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSummandFaithfulness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCentralSubrepresentationScalar
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalFiniteMatrixRepresentation

/-!
# Actual irreducible matrix summands of the original Hermitian action

The matrices are coordinates of the original spanning simple submodules.
Original inclusion naturality proves faithfulness of their actual
differentials and reality of their full central scalar actions.

The existing finite-basis equivalence is a proof bridge from each original
summand to its matrix coordinates. The representation-to-group-algebra
module correspondence and its existing ambient equivalence retain the
original subspaces. Home node:
`unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open scoped MonoidAlgebra ContDiff Manifold Matrix Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local instance originalFamilyRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance (priority := 100) originalFamilyRealModule (W : Type*) [AddCommGroup W] [Module ℂ W] :
    Module ℝ W := Module.restrictScalars ℝ ℂ W
local instance (priority := 100) originalFamilyRealTower (W : Type*) [AddCommGroup W] [Module ℂ W] :
    IsScalarTower ℝ ℂ W := IsScalarTower.restrictScalars ℝ ℂ W

private theorem irreducible_of_original_representation_equiv
    {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ G V) (π : Representation ℂ G W)
    [Representation.IsIrreducible τ] (e : Representation.Equiv τ π) :
    Representation.IsIrreducible π := by
  let f := Representation.IntertwiningMap.equivLinearMapAsModule τ π e.toIntertwiningMap
  have hf : Function.Bijective f := e.bijective
  let : IsSimpleModule ℂ[G] π.asModule :=
    (f.isSimpleModule_iff_of_bijective hf).mp inferInstance
  exact (Representation.irreducible_iff_isSimpleModule_asModule π).mpr inferInstance

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3500000 in
/-- Construct the actual irreducible smooth matrix family from the
original spanning summands; derive its group separation, actual
differential faithfulness and real actions of the entire Lie centre.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_original_irreducible_matrix_family
    {E H G V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [I.Boundaryless] [Group G] [TopologicalSpace G] [ChartedSpace H G]
    [LieGroup I ∞ G] [T2Space G] [ConnectedSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ G V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hadj : ∀ g : G, ∃ h : G, (ρ g).adjoint = ρ h)
    (hfaith : Function.Injective (finiteRepresentationDifferential hV ρ hρ))
    (hsym : ∀ Z ∈ LieAlgebra.center ℝ (GroupLieAlgebra I G),
      (finiteRepresentationDifferential hV ρ hρ Z).IsSymmetric) :
    ∃ (s : Finset (Submodule ℂ[G] ρ.asModule))
      (hfinite : ∀ P : s, Module.Finite ℂ P.val)
      (R : ∀ P : s, G →* (Matrix (Fin (Module.finrank ℂ P.val))
        (Fin (Module.finrank ℂ P.val)) ℂ)ˣ)
      (hR : ∀ P : s, ContMDiff I
        𝓘(ℝ, Matrix (Fin (Module.finrank ℂ P.val)) (Fin (Module.finrank ℂ P.val)) ℂ) ∞ (R P)),
      let e (P : s) := letI := hfinite P; (Module.finBasis ℂ P.val).equivFun
      let τ (P : s) := Representation.ofModule' (k := ℂ) (G := G) P.val
      let π (P : s) := ((e P).conjAlgEquiv ℂ).toMonoidHom.comp (τ P)
      sSup (s : Set (Submodule ℂ[G] ρ.asModule)) = ⊤ ∧
      (∀ P : s, 0 < Module.finrank ℂ P.val) ∧
      (∀ P : s, Representation.IsIrreducible (π P)) ∧
      (∀ P g v, π P g v =
        (R P g : Matrix (Fin (Module.finrank ℂ P.val))
          (Fin (Module.finrank ℂ P.val)) ℂ) *ᵥ v) ∧
      (∀ x y : G, (∀ P, R P x = R P y) → ρ x = ρ y) ∧
      (∀ X : GroupLieAlgebra I G,
        (∀ P, LieGroups.unitsLieAlgebraEquiv (LieGroups.homLieHom (R P) (hR P) X) = 0) → X = 0) ∧
      ∀ Z ∈ LieAlgebra.center ℝ (GroupLieAlgebra I G), ∀ P : s,
        ∃ r : ℝ, LieGroups.unitsLieAlgebraEquiv (LieGroups.homLieHom (R P) (hR P) Z) =
          (r : ℂ) • (1 : Matrix (Fin (Module.finrank ℂ P.val))
            (Fin (Module.finrank ℂ P.val)) ℂ) := by
  let := hV
  obtain ⟨s, htop, hfamily⟩ :=
    exists_finite_spanning_smooth_irreducible_summands I hV ρ hρ hadj
  let hfinite (P : s) : Module.Finite ℂ P.val := Classical.choose (hfamily P).2.2.2.2
  let τ (P : s) := Representation.ofModule' (k := ℂ) (G := G) P.val
  have hτ (P : s) : IsSmoothFiniteRepresentation (I := I) (hfinite P) (τ P) :=
    Classical.choose_spec (hfamily P).2.2.2.2
  let e (P : s) := letI := hfinite P; (Module.finBasis ℂ P.val).equivFun
  have hex (P : s) :
      ∃ (RP : G →* (Matrix (Fin (Module.finrank ℂ P.val))
          (Fin (Module.finrank ℂ P.val)) ℂ)ˣ)
        (hRP : ContMDiff I 𝓘(ℝ, Matrix (Fin (Module.finrank ℂ P.val))
          (Fin (Module.finrank ℂ P.val)) ℂ) ∞ RP),
        (∀ g w, e P (τ P g w) = (RP g : Matrix (Fin (Module.finrank ℂ P.val))
          (Fin (Module.finrank ℂ P.val)) ℂ) *ᵥ e P w) ∧
        (∀ X w, e P (finiteRepresentationDifferential (hfinite P) (τ P) (hτ P) X w) =
          LieGroups.unitsLieAlgebraEquiv (LieGroups.homLieHom RP hRP X) *ᵥ e P w) ∧
        (∀ X, Matrix.trace (LieGroups.unitsLieAlgebraEquiv (LieGroups.homLieHom RP hRP X)) =
          LinearMap.trace ℂ P.val
            (finiteRepresentationDifferential (hfinite P) (τ P) (hτ P) X)) ∧
        ∀ X r, finiteRepresentationDifferential (hfinite P) (τ P) (hτ P) X =
          (r : ℂ) • (1 : Module.End ℂ P.val) →
          LieGroups.unitsLieAlgebraEquiv (LieGroups.homLieHom RP hRP X) =
            (r : ℂ) • (1 : Matrix (Fin (Module.finrank ℂ P.val))
              (Fin (Module.finrank ℂ P.val)) ℂ) := by
    letI := hfinite P
    exact exists_smooth_matrix_realizing_original_finite_representation I
      (hfinite P) (τ P) (hτ P)
  choose R hR hact hdiff htrace hscalar using hex
  let π (P : s) := ((e P).conjAlgEquiv ℂ).toMonoidHom.comp (τ P)
  have hpositive (P : s) : 0 < Module.finrank ℂ P.val := by
    letI := hfinite P
    letI : IsSimpleModule ℂ[G] P.val := (hfamily P).1
    letI : Nontrivial P.val := IsSimpleModule.nontrivial ℂ[G] P.val
    exact Module.finrank_pos
  have hirr (P : s) : Representation.IsIrreducible (π P) := by
    letI : Representation.IsIrreducible (τ P) := (hfamily P).2.1
    let eP : Representation.Equiv (τ P) (π P) := Representation.Equiv.mk (e P) (by
      intro g
      apply LinearMap.ext
      intro w
      change e P (τ P g w) = e P (τ P g ((e P).symm (e P w)))
      rw [LinearEquiv.symm_apply_apply])
    exact irreducible_of_original_representation_equiv (τ P) (π P) eP
  have hπ (P : s) (g : G) (v : Fin (Module.finrank ℂ P.val) → ℂ) :
      π P g v = (R P g : Matrix (Fin (Module.finrank ℂ P.val))
        (Fin (Module.finrank ℂ P.val)) ℂ) *ᵥ v := by
    change e P (τ P g ((e P).symm v)) = _
    have h := hact P g ((e P).symm v)
    simpa only [LinearEquiv.apply_symm_apply] using h
  have hgroup (x y : G) (hxy : ∀ P : s, R P x = R P y) : ρ x = ρ y := by
    apply original_action_eq_of_spanning_summand_actions ρ s htop x y
    intro P
    apply LinearMap.ext
    intro w
    apply (e P).injective
    rw [hact P x, hact P y, hxy P]
  have hfaithR (X : GroupLieAlgebra I G)
      (hX : ∀ P : s, LieGroups.unitsLieAlgebraEquiv
        (LieGroups.homLieHom (R P) (hR P) X) = 0) : X = 0 := by
    apply finiteRepresentationDifferential_jointly_faithful_of_spanning_summands
      I hV ρ hρ hfaith s htop hfinite hτ X
    intro P
    apply LinearMap.ext
    intro w
    change finiteRepresentationDifferential (hfinite P) (τ P) (hτ P) X w = 0
    apply (e P).injective
    rw [hdiff P X, hX P]
    simp
  refine ⟨s, hfinite, R, hR, htop, hpositive, hirr, hπ, hgroup, hfaithR, ?_⟩
  intro Z hZ P
  letI : Representation.IsIrreducible (τ P) := (hfamily P).2.1
  letI : IsSimpleModule ℂ[G] P.val := (hfamily P).1
  letI : Nontrivial P.val := IsSimpleModule.nontrivial ℂ[G] P.val
  let j : P.val →ₗ[ℂ] V :=
    ρ.asModuleEquiv.toLinearMap.comp (P.val.subtype.restrictScalars ℂ)
  obtain ⟨r, hr⟩ := exists_real_scalar_original_central_subrepresentation I
    hV (hfinite P) ρ (τ P) hρ (hτ P) j (hfamily P).2.2.1
    (hfamily P).2.2.2.1 Z hZ (hsym Z hZ)
  exact ⟨r, hscalar P Z r hr⟩

end Langlands.RealCoveringGroups
