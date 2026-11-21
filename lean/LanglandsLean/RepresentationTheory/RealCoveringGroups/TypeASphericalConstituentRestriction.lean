import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeASphericalFixedLine
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeASphericalDistinguishedQuotient
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeASphericalInductionRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeASphericalCentralDirections
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeADeterminantKernelAtlas
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACofactorRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalSubquotientReparametrization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedRestrictionComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedRestrictionUnitarity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothInducedCompactAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothRepresentationRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFiniteSubrepresentations

/-! # Restriction of spherical simple subquotients in type A -/

noncomputable section

open Matrix Representation
open scoped ContDiff Manifold Matrix.Norms.Operator LieGroup TensorProduct

namespace Langlands.RealCoveringGroups

open scoped SpecialLinearCofactor SpecialOrthogonalCayley

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local irreducible] smoothFiniteCoinducedSubrepresentation normalizedInducingRepresentation
set_option quotPrecheck false

variable {J : Type*} [Fintype J] [LinearOrder J]

local notation "M" => Matrix J J ℝ
local notation "GL" => Matrix.GeneralLinearGroup J ℝ
local notation "SL" => Matrix.SpecialLinearGroup J ℝ
local notation "SO" => ↥(Matrix.specialOrthogonalGroup J ℝ)
local notation "B" => typeAUpperTriangularSubgroup J
local notation "K" => typeAGeneralLinearOrthogonalSubgroup J
local notation "H" => (GeneralLinearGroup.det.comp (K).subtype).ker
local notation "u" => (SpecialLinearGroup.toGL : SL →* GL)
local notation "i" => specialOrthogonalToSpecialLinear J
local notation "D" => (B).comap u
local notation "bₛ" => (u).subgroupComap B
local notation "q" => (typeASpecialOrthogonalEquivDeterminantKernel (J := J)).symm.toMonoidHom
local notation "Iₘ" => 𝓘(ℝ, M)
local notation "Iₛ" => 𝓘(ℝ, ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)))
local notation "Iₗ" j => 𝓘(ℝ, ↥(specialLinearCofactorSpace j))
local notation "𝔤" => GroupLieAlgebra Iₘ GL
local notation "𝔰" j => GroupLieAlgebra (Iₗ j) SL
local notation "Dᵤ" j => LieGroups.homLieDifferential (I := Iₗ j) (J := Iₘ) u

local instance typeAConstituentSLRegularity (j : J) :
    LieGroup (Iₗ j) (minSmoothness ℝ 3) SL :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local instance typeAConstituentRealModule
    (V : Type*) [AddCommGroup V] [Module ℂ V] : Module ℝ V :=
  Module.restrictScalars ℝ ℂ V

local instance typeAConstituentScalarTower
    (V : Type*) [AddCommGroup V] [Module ℂ V] : IsScalarTower ℝ ℂ V :=
  IsScalarTower.restrictScalars ℝ ℂ V

private theorem finrank_invariants_of_surjective_comp {G G' W : Type*}
    [Group G] [Group G'] [AddCommGroup W] [Module ℂ W] (π : Representation ℂ G' W)
    (q₀ : G →* G') (hq₀ : Function.Surjective q₀) :
    Module.finrank ℂ (Representation.invariants (π.comp q₀)) =
      Module.finrank ℂ (Representation.invariants π) := by
  rw [invariants_comp_eq_of_surjective π q₀ hq₀]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2800000 in
/-- Restriction identifies the original spherical simple subquotients
through the special orthogonal inclusion and the trace-zero Lie projection.
The spherical simple subquotient on the special linear side exists.

Blueprint: unitary_shimura.type_a_spherical_constituent_restriction
-/
theorem exists_equiv_typeASphericalConstituentRestriction (j : J)
    (ν : (J → ℝ) →ₗ[ℝ] ℂ) (hν : ν 1 = 0)
    (roots : Finset ((J → ℝ) →ₗ[ℝ] ℝ)) (hroots : ∀ a ∈ roots, a 1 = 0) :
    let σ := normalizedInducingRepresentation (1 : B →* Unit) typeAUpperTriangularLog
      (Representation.trivial ℂ Unit ℂ) roots ν
    let F := smoothFiniteCoinducedSubrepresentation Iₘ (K).subtype (B).subtype σ
    let Fₛ := smoothFiniteCoinducedSubrepresentation (Iₗ j) i (D).subtype (σ.comp bₛ)
    let ρ : Representation ℂ K F.toSubmodule := F.toRepresentation
    let π : Representation ℂ SO Fₛ.toSubmodule := Fₛ.toRepresentation
    let d := differentiatedInducedAction (I := Iₘ) (K).subtype (B).subtype σ
    let dₛ := differentiatedInducedAction (I := Iₗ j) i (D).subtype (σ.comp bₛ)
    HasDistinguishedJointTypeSubquotient (g := ℂ ⊗[ℝ] (𝔰 j)) (W := Fₛ.toSubmodule)
      (Representation.trivial ℂ SO ℂ) π dₛ ∧
      ∃ t : 𝔤 →ₗ⁅ℝ⁆ (𝔰 j), (∀ Y : 𝔰 j, t ((Dᵤ j) Y) = Y) ∧
        HasDistinguishedSubquotientRestrictionComparison
          (V := F.toSubmodule) (W := Fₛ.toSubmodule) ρ d H π dₛ q
          (complexificationLieHom t) (Representation.trivial ℂ K ℂ) := by
  intro σ F Fₛ ρ π d dₛ
  let : AddCommGroup F.toSubmodule := Submodule.addCommGroup (R := ℂ)
    («M» := Representation.coindV (B).subtype σ) F.toSubmodule
  let : AddCommGroup Fₛ.toSubmodule := Submodule.addCommGroup (R := ℂ)
    («M» := Representation.coindV (D).subtype (σ.comp bₛ)) Fₛ.toSubmodule
  let : LieRing (Module.End ℂ F.toSubmodule) := LieRing.ofAssociativeRing
  let : LieRing (Module.End ℂ Fₛ.toSubmodule) := LieRing.ofAssociativeRing
  let p := typeASpecialOrthogonalEquivDeterminantKernel (J := J)
  obtain ⟨e₀, _, he₀⟩ := exists_equiv_typeASphericalPrincipalSeriesRestriction j ν hν roots hroots
  let eV : Representation.Equiv (ρ.comp (H).subtype) (π.comp q) :=
    .mk e₀.toLinearEquiv (fun k ↦ by
      apply LinearMap.ext
      intro f
      have hk : ((p (q k) : H) : K) = (k : K) := congrArg Subtype.val (p.apply_symm_apply k)
      change e₀ (ρ (k : K) f) = π (q k) (e₀ f)
      calc
        _ = e₀ (ρ ((p (q k) : H) : K) f) :=
          congrArg (fun x : K ↦ e₀ (ρ x f)) hk.symm
        _ = _ := e₀.toIntertwiningMap.isIntertwining _ _ (q k) f)
  obtain ⟨_, _, _, hdim⟩ := exists_typeASphericalFixedLine j ν roots
  let := typeADeterminantKernelChartedSpace (J := J)
  let : CompactSpace (H : Type _) := compactSpace_typeADeterminantKernel
  let : (H).FiniteIndex := finiteIndex_typeAOrthogonalDeterminantKernel
  let : IsTopologicalGroup SO := topologicalGroup_of_lieGroup Iₛ ∞
  have hs : IsSmoothLocallyFinite (I := Iₛ) («K» := SO) (V := Fₛ.toSubmodule) π :=
    isSmoothLocallyFinite_smoothFiniteCoinduced (Iₗ j) Iₛ i (D).subtype (σ.comp bₛ)
      (contMDiff_specialOrthogonalToSpecialLinear_cofactor j)
  have hs_q : IsSmoothLocallyFinite (I := Iₛ) («K» := H) (V := Fₛ.toSubmodule) (π.comp q) :=
    IsSmoothLocallyFinite.comp (V := Fₛ.toSubmodule) hs q
      contMDiff_typeADeterminantKernel_to_specialOrthogonal
  have hρ : IsSmoothLocallyFinite (I := Iₛ) («K» := H) (V := F.toSubmodule) (ρ.comp (H).subtype) :=
    IsSmoothLocallyFinite.of_injective (V := F.toSubmodule) (W := Fₛ.toSubmodule)
      hs_q eV.toIntertwiningMap eV.injective
  have hq : Function.Surjective q := p.symm.surjective
  have hdimq : Module.finrank ℂ (Representation.invariants (k := ℂ) (G := H)
      (V := Fₛ.toSubmodule) (π.comp q)) = 1 :=
    (finrank_invariants_of_equiv (V := F.toSubmodule) (W := Fₛ.toSubmodule) eV).symm.trans hdim
  have hdimSO : Module.finrank ℂ (Representation.invariants (k := ℂ) (G := SO)
      (V := Fₛ.toSubmodule) π) = 1 :=
    (finrank_invariants_of_surjective_comp (W := Fₛ.toSubmodule) π q hq).symm.trans hdimq
  have hDₛ := hasDistinguishedJointTypeSubquotient_trivial_of_finrank_invariants_eq_one
    (I := Iₛ) («K» := SO) (g := ℂ ⊗[ℝ] (𝔰 j)) (V := Fₛ.toSubmodule) π dₛ hs hdimSO
  constructor
  · exact hDₛ
  obtain ⟨t, hleft, ht⟩ := exists_typeASpecialLinear_tangent_projection j
  refine ⟨t, hleft, ?_⟩
  let tℂ := complexificationLieHom t
  let U : (ℂ ⊗[ℝ] (𝔰 j)) →ₗ[ℝ] (ℂ ⊗[ℝ] 𝔤) :=
    TensorProduct.map LinearMap.id ((Dᵤ j)).toLinearMap
  have hsurj : Function.Surjective tℂ := by
    intro Y
    refine ⟨U Y, ?_⟩
    induction Y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add X Y hX hY => simp only [map_add, hX, hY]
    | tmul z Y =>
      change t.toLinearMap.baseChange ℂ (U (z ⊗ₜ[ℝ] Y)) = _
      have hU : U (z ⊗ₜ[ℝ] Y) = z ⊗ₜ[ℝ] (Dᵤ j) Y := by
        dsimp only [U]
        rw [TensorProduct.map_tmul, LinearMap.id_apply]
        rfl
      rw [hU, LinearMap.baseChange_tmul]
      exact congrArg (fun x ↦ z ⊗ₜ[ℝ] x) (hleft Y)
  have hL (X : ℂ ⊗[ℝ] 𝔤) (f : F.toSubmodule) :
      eV (d X f) = dₛ (tℂ X) (eV f) := by
    have h := typeASphericalDifferentiatedAction_ofProjection
      (K).subtype j ν hν roots hroots t ht X
    change d (U (tℂ X)) = d X at h
    exact (congrArg (fun a : Module.End ℂ F.toSubmodule ↦ eV (a f)) h.symm).trans
      (he₀ (tℂ X) f)
  let adj (g : K) (X : ℂ ⊗[ℝ] 𝔤) :=
    TensorProduct.map (LinearMap.id : ℂ →ₗ[ℝ] ℂ)
      (LieGroups.lieAdjoint (I := Iₘ) (g : GL)).toLinearMap X
  have hcov (g : K) (X : ℂ ⊗[ℝ] 𝔤) (f : F.toSubmodule) :
      ρ g (d X f) = d (adj g X) (ρ g f) :=
    differentiatedInducedAction_covariant (K).subtype (B).subtype σ g X f
  exact hasDistinguishedSubquotientRestrictionComparison_of_surjective_restriction_equiv
    (I := Iₛ) (V := F.toSubmodule) (W := Fₛ.toSubmodule) ρ d H π dₛ q tℂ
    (Representation.trivial ℂ K ℂ)
    hq hsurj adj hcov eV hL hρ hdim (fun _ _ ↦ rfl)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- At the scalar-trivial extension of a spherical parameter, the
general and special linear constituents are unitarizable simultaneously.

Blueprint: unitary_shimura.type_a_spherical_constituent_restriction
-/
theorem isUnitarizable_typeASphericalConstituent_iff (j : J)
    (ν : (J → ℝ) →ₗ[ℝ] ℂ) (hν : ν 1 = 0)
    (roots : Finset ((J → ℝ) →ₗ[ℝ] ℝ)) (hroots : ∀ a ∈ roots, a 1 = 0) :
    let σ := normalizedInducingRepresentation (1 : B →* Unit) typeAUpperTriangularLog
      (Representation.trivial ℂ Unit ℂ) roots ν
    let F := smoothFiniteCoinducedSubrepresentation Iₘ (K).subtype (B).subtype σ
    let Fₛ := smoothFiniteCoinducedSubrepresentation (Iₗ j) i (D).subtype (σ.comp bₛ)
    let ρ : Representation ℂ K F.toSubmodule := F.toRepresentation
    let π : Representation ℂ SO Fₛ.toSubmodule := Fₛ.toRepresentation
    let d := differentiatedInducedAction (I := Iₘ) (K).subtype (B).subtype σ
    let dₛ := differentiatedInducedAction (I := Iₗ j) i (D).subtype (σ.comp bₛ)
    IsUnitarizableDistinguishedConstituent (V := F.toSubmodule)
      ρ d (Representation.trivial ℂ K ℂ) ↔
      IsUnitarizableDistinguishedConstituent (V := Fₛ.toSubmodule)
        π dₛ (Representation.trivial ℂ SO ℂ) := by
  intro σ F Fₛ ρ π d dₛ
  let : AddCommGroup F.toSubmodule := Submodule.addCommGroup (R := ℂ)
    («M» := Representation.coindV (B).subtype σ) F.toSubmodule
  let : AddCommGroup Fₛ.toSubmodule := Submodule.addCommGroup (R := ℂ)
    («M» := Representation.coindV (D).subtype (σ.comp bₛ)) Fₛ.toSubmodule
  let : LieRing (Module.End ℂ F.toSubmodule) := LieRing.ofAssociativeRing
  let : LieRing (Module.End ℂ Fₛ.toSubmodule) := LieRing.ofAssociativeRing
  let : (H).FiniteIndex := finiteIndex_typeAOrthogonalDeterminantKernel
  obtain ⟨hDₛ, t, hleft, hcomp⟩ := exists_equiv_typeASphericalConstituentRestriction j ν hν roots hroots
  have hD := hasDistinguished_typeASphericalGeneralLinearSubquotient j ν roots
  have ht : Function.Surjective t := fun Y ↦ ⟨(Dᵤ j) Y, hleft Y⟩
  have hq : Function.Surjective q :=
    (typeASpecialOrthogonalEquivDeterminantKernel (J := J)).symm.surjective
  let adj (g : K) : 𝔤 →ₗ[ℝ] 𝔤 :=
    (LieGroups.lieAdjoint (I := Iₘ) (g : GL)).toLinearMap
  have hcov (g : K) (X : ℂ ⊗[ℝ] 𝔤) (f : F.toSubmodule) :
      ρ g (d X f) = d (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℝ] ℂ) (adj g) X) (ρ g f) :=
    differentiatedInducedAction_covariant (K).subtype (B).subtype σ g X f
  have hc (z : ℂ) (X : 𝔤) :
      complexificationLieHom t (z ⊗ₜ[ℝ] X) = z ⊗ₜ[ℝ] t X :=
    LinearMap.baseChange_tmul t.toLinearMap z X
  exact isUnitarizableDistinguishedConstituent_iff_of_surjective_real_restriction_comparison
    (V := F.toSubmodule) (W := Fₛ.toSubmodule) ρ d H π dₛ (Representation.trivial ℂ K ℂ)
    q hq t ht (complexificationLieHom t) hc adj hcov hD hDₛ hcomp

end Langlands.RealCoveringGroups
