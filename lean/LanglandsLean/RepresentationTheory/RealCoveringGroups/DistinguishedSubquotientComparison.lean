import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedSubquotientRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalCompactMultiplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.InvariantFormEquivalence

/-!
# Comparison with the spherical distinguished subquotient after restriction

The restricted joint action algebra is a subalgebra of the original one.
The original submodule and quotient therefore remain a subquotient after
restriction of scalars. Uniqueness of a simple subquotient containing the
trivial compact type identifies the two group and Lie algebra actions.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ K V) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V)

private theorem jointActionAlgebra_comp_le {H : Type*} [Group H] (f : H →* K) :
    jointActionAlgebra (ρ.comp f) σ ≤ jointActionAlgebra ρ σ := by
  apply Algebra.adjoin_mono
  rintro a (⟨h, rfl⟩ | ⟨X, rfl⟩)
  · exact Or.inl ⟨f h, rfl⟩
  · exact Or.inr ⟨X, rfl⟩

section SphericalExistence

variable {E C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace C] {I : ModelWithCorners ℝ E C}
  [TopologicalSpace K] [ChartedSpace C K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
  [Module ℝ V] [IsScalarTower ℝ ℂ V]

/-- A one-dimensional fixed space in a smooth locally finite compact
representation gives the distinguished simple spherical subquotient for
any supplied complex Lie algebra action.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem hasDistinguishedJointTypeSubquotient_trivial_of_finrank_invariants_eq_one
    (hρ : IsSmoothLocallyFinite (I := I) ρ)
    (hdim : Module.finrank ℂ ρ.invariants = 1) :
    HasDistinguishedJointTypeSubquotient (Representation.trivial ℂ K ℂ) ρ σ := by
  let μ := Representation.trivial ℂ K ℂ
  have hμ : IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ ℂ) μ :=
    (isSmoothFiniteRepresentation_iff_contMDiff _ μ (LinearEquiv.refl ℂ ℂ)).mpr
      (fun v ↦ contMDiff_const)
  apply hasDistinguishedTypeSubquotient_of_finrank_eq_one (jointActionCompactHom ρ σ) hμ
  · simpa only [algebraActionRepresentation_jointActionCompactHom] using hρ
  · rw [algebraActionRepresentation_jointActionCompactHom]
    exact (finrank_invariants_eq_finrank_intertwiningMap_trivial ρ).symm.trans hdim

end SphericalExistence

section Restriction

variable [TopologicalSpace K] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  {U : Type*} [AddCommGroup U] [Module ℂ U]
  (H : Subgroup K) [H.Normal] [H.FiniteIndex]
  {E C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace C] {I : ModelWithCorners ℝ E C} [ChartedSpace C H]
  [IsTopologicalGroup H] [T2Space H] [CompactSpace H]

local instance (S : Submodule (jointActionAlgebra ρ σ) V) : AddCommGroup S :=
  Submodule.addCommGroup (R := jointActionAlgebra ρ σ) (M := V) S

local instance (P : Submodule (jointActionAlgebra (ρ.comp H.subtype) σ) V) : AddCommGroup P :=
  Submodule.addCommGroup (R := jointActionAlgebra (ρ.comp H.subtype) σ) (M := V) P

local notation "A" => jointActionAlgebra ρ σ
local notation "R" => jointActionAlgebra (ρ.comp H.subtype) σ
local notation "κ" => jointActionCompactHom ρ σ
local notation "κ₀" => jointActionCompactHom (ρ.comp H.subtype) σ

set_option maxHeartbeats 2200000 in
/-- The restriction of a simple subquotient containing a compact type trivial
on the normal finite-index subgroup is isomorphic to every simple spherical
subquotient of the restricted ambient representation. The isomorphism
intertwines the compact group and complex Lie algebra actions.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_equiv_spherical_subquotient_restriction
    (adj : K → g → g)
    (hcov : ∀ k X v, ρ k (σ X v) = σ (adj k X) (ρ k v))
    (hρ : IsSmoothLocallyFinite (I := I) (ρ.comp H.subtype))
    (hdim : Module.finrank ℂ (Representation.invariants (ρ.comp H.subtype)) = 1)
    (μ : Representation ℂ K U) (hμ : ∀ (k : H) u, μ k u = u)
    (S : Submodule A V) (T : Submodule A S) (hS : IsSimpleModule A (S ⧸ T))
    (f : μ.IntertwiningMap (algebraActionRepresentation κ (S ⧸ T))) (hf : f ≠ 0)
    (P : Submodule R V) (N : Submodule R P) (hP : IsSimpleModule R (P ⧸ N))
    (w₀ : Representation.invariants (algebraActionRepresentation κ₀ (P ⧸ N))) (hw₀ : w₀ ≠ 0) :
    ∃ e : Representation.Equiv
      ((algebraActionRepresentation κ (S ⧸ T)).comp H.subtype)
      (algebraActionRepresentation κ₀ (P ⧸ N)),
      ∀ (X : g) (v : S ⧸ T), e (jointActionModuleLieHom ρ σ (S ⧸ T) X v) =
        jointActionModuleLieHom (ρ.comp H.subtype) σ (P ⧸ N) X (e v) := by
  classical
  let := hS
  let hle := jointActionAlgebra_comp_le ρ σ H.subtype
  let : Module R A := (Subalgebra.inclusion hle).toModule
  let : IsScalarTower R A V := Subalgebra.inclusion.isScalarTower_right hle V
  let S₀ : Submodule R V := S.restrictScalars R
  let T₀ : Submodule R S₀ := T.restrictScalars R
  let e₀ : (S₀ ⧸ T₀) ≃ₗ[R] (S ⧸ T) := Submodule.Quotient.restrictScalarsEquiv R T
  obtain ⟨u, hu⟩ : ∃ u, f u ≠ 0 := by
    by_contra! h
    exact hf (DFunLike.ext _ _ h)
  let w : Representation.invariants
      ((algebraActionRepresentation κ (S ⧸ T)).comp H.subtype) :=
    ⟨f u, fun k ↦ by
      change algebraActionRepresentation κ (S ⧸ T) (k : K) (f u) = f u
      rw [← f.isIntertwining μ _ k u, hμ k u]⟩
  have hw : w ≠ 0 := fun he ↦ hu (congrArg Subtype.val he)
  obtain ⟨_, hs⟩ := isSimpleModule_restriction_of_simpleSubquotient ρ σ H adj hcov hρ
    S.subtype Subtype.val_injective T.mkQ T.mkQ_surjective hdim w hw
  let : Nontrivial (S ⧸ T) := IsSimpleModule.nontrivial A (S ⧸ T)
  have hsR : IsSimpleModule R (S ⧸ T) := by
    apply (isSimpleModule_jointActionModule_iff (ρ.comp H.subtype) σ).mpr
    intro Q hK hLie
    let := hs
    exact (isSimpleModule_jointActionModule_iff
      ((algebraActionRepresentation κ (S ⧸ T)).comp H.subtype)
      (jointActionModuleLieHom ρ σ (S ⧸ T))).mp inferInstance Q hK hLie
  let : IsSimpleModule R (S ⧸ T) := hsR
  have hs₀ : IsSimpleModule R (S₀ ⧸ T₀) := IsSimpleModule.congr e₀
  have hD := hasDistinguishedJointTypeSubquotient_trivial_of_finrank_invariants_eq_one
    (ρ.comp H.subtype) σ hρ hdim
  rcases hD with ⟨P', N', _, _, huniq⟩
  let μ₀ := Representation.trivial ℂ H ℂ
  let a : μ₀.IntertwiningMap (algebraActionRepresentation κ₀ (S₀ ⧸ T₀)) :=
    ⟨(LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (e₀.symm (w : S ⧸ T)), fun k ↦ by
      apply LinearMap.ext
      intro c
      change c • e₀.symm (w : S ⧸ T) =
        algebraActionRepresentation κ₀ (S₀ ⧸ T₀) k (c • e₀.symm (w : S ⧸ T))
      rw [map_smul]
      apply congrArg (c • ·)
      change e₀.symm (w : S ⧸ T) = κ₀ k • e₀.symm (w : S ⧸ T)
      rw [← e₀.symm.map_smul]
      exact (congrArg e₀.symm (w.property k)).symm⟩
  have ha : a ≠ 0 := by
    intro h
    apply hw
    apply Subtype.ext
    change (w : S ⧸ T) = 0
    have he := congrArg e₀ (DFunLike.congr_fun h (1 : ℂ))
    change e₀ ((1 : ℂ) • e₀.symm (w : S ⧸ T)) = e₀ 0 at he
    simpa only [one_smul, e₀.apply_symm_apply, map_zero] using he
  let b : μ₀.IntertwiningMap (algebraActionRepresentation κ₀ (P ⧸ N)) :=
    ⟨(LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (w₀ : P ⧸ N), fun k ↦ by
      apply LinearMap.ext
      intro c
      change c • (w₀ : P ⧸ N) =
        algebraActionRepresentation κ₀ (P ⧸ N) k (c • (w₀ : P ⧸ N))
      rw [map_smul, w₀.property k]⟩
  have hb : b ≠ 0 := by
    intro h
    apply hw₀
    apply Subtype.ext
    change (w₀ : P ⧸ N) = 0
    have he := DFunLike.congr_fun h (1 : ℂ)
    change (1 : ℂ) • (w₀ : P ⧸ N) = 0 at he
    simpa only [one_smul] using he
  obtain ⟨es⟩ := huniq S₀ T₀ hs₀ a ha
  obtain ⟨ep⟩ := huniq P N hP b hb
  let eR := e₀.symm.trans (es.symm.trans ep)
  let e : Representation.Equiv
      ((algebraActionRepresentation κ (S ⧸ T)).comp H.subtype)
      (algebraActionRepresentation κ₀ (P ⧸ N)) :=
    .mk (eR.restrictScalars ℂ) (fun k ↦ by
      apply LinearMap.ext
      intro v
      exact eR.map_smul (κ₀ k) v)
  refine ⟨e, fun X v ↦ ?_⟩
  exact eR.map_smul
    (⟨σ X, Algebra.subset_adjoin (Or.inr ⟨X, rfl⟩)⟩ : R) v

end Restriction

end Langlands.RealCoveringGroups

namespace Langlands.RealCoveringGroups

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L V U : Type*} [Group K] [TopologicalSpace K] [LieRing L] [LieAlgebra ℝ L]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
  (ρ : Representation ℂ K V) (d : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ V)
  (H : Subgroup K) [H.Normal] [H.FiniteIndex]
  {E C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace C] {I : ModelWithCorners ℝ E C} [ChartedSpace C H]
  [IsTopologicalGroup H] [T2Space H] [CompactSpace H]

local instance (W : Type*) [AddCommGroup W] [Module ℂ W] : Module ℝ W :=
  Module.restrictScalars ℝ ℂ W
local instance (W : Type*) [AddCommGroup W] [Module ℂ W] : IsScalarTower ℝ ℂ W :=
  IsScalarTower.restrictScalars ℝ ℂ W

local instance (S : Submodule (jointActionAlgebra ρ d) V) : AddCommGroup S :=
  Submodule.addCommGroup (R := jointActionAlgebra ρ d) (M := V) S
local instance (P : Submodule (jointActionAlgebra (ρ.comp H.subtype) d) V) : AddCommGroup P :=
  Submodule.addCommGroup (R := jointActionAlgebra (ρ.comp H.subtype) d) (M := V) P

local notation "A" => jointActionAlgebra ρ d
local notation "R" => jointActionAlgebra (ρ.comp H.subtype) d
local notation "κ" => jointActionCompactHom ρ d
local notation "κ₀" => jointActionCompactHom (ρ.comp H.subtype) d

set_option maxHeartbeats 1600000 in
/-- Unitarizability of the distinguished constituent is equivalent to
unitarizability of a simple spherical subquotient of the restricted ambient
representation, under the original covariance and fixed-space hypotheses.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem isUnitarizableDistinguishedConstituent_iff_spherical_subquotient
    (adj : K → L →ₗ[ℝ] L)
    (hcov : ∀ k X v, ρ k (d X v) =
      d (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℝ] ℂ) (adj k) X) (ρ k v))
    (hρ : IsSmoothLocallyFinite (I := I) (ρ.comp H.subtype))
    (hdim : Module.finrank ℂ (Representation.invariants (ρ.comp H.subtype)) = 1)
    (μ : Representation ℂ K U) (hμ : ∀ (k : H) u, μ k u = u)
    (hD : HasDistinguishedJointTypeSubquotient μ ρ d)
    (S : Submodule A V) (T : Submodule A S) (hS : IsSimpleModule A (S ⧸ T))
    (f : μ.IntertwiningMap (algebraActionRepresentation κ (S ⧸ T))) (hf : f ≠ 0)
    (P : Submodule R V) (N : Submodule R P) (hP : IsSimpleModule R (P ⧸ N))
    (w : Representation.invariants (algebraActionRepresentation κ₀ (P ⧸ N))) (hw : w ≠ 0) :
    IsUnitarizableDistinguishedConstituent ρ d μ ↔
      IsUnitarizableJointAction (ρ.comp H.subtype) d (P ⧸ N) := by
  obtain ⟨_, _, hU⟩ := distinguished_subquotient_restriction ρ d H adj hcov hρ hdim
    μ hμ hD S T hS f hf
  obtain ⟨e, he⟩ := exists_equiv_spherical_subquotient_restriction ρ d H
    (fun k ↦ TensorProduct.map (LinearMap.id : ℂ →ₗ[ℝ] ℂ) (adj k)) hcov hρ hdim
    μ hμ S T hS f hf P N hP w hw
  exact hU.trans (isUnitarizable_iff_of_intertwining_equiv e
    (fun X v ↦ he (1 ⊗ₜ[ℝ] X) v))

end Langlands.RealCoveringGroups
