import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBPositiveCoordinateReindex
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteLiftedPlanes
import TauCeti.Geometry.Lie.AutomaticSmoothness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothExternalTensorGroupDecomposition
import LanglandsLean.RepresentationTheory.RealCoveringGroups.QuotientRepresentationIrreducibility
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationLevelRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootRotations

/-! Smooth transport from the original compact subgroup to its covering product. -/

noncomputable section

open CategoryTheory Matrix Module Representation RealCoveringGroup LieAlgebra LieModule
open scoped ContDiff Manifold TensorProduct Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false
set_option Elab.async false

local instance originalTransportRealModule (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V
local instance originalTransportScalarTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V
local instance originalTransportTensorGroup (V W : Type*)
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] :
    AddCommGroup (V ⊗[ℂ] W) := TensorProduct.addCommGroup

section NormalizedData

variable {EG EK EP HG HK HP G K P : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  [TopologicalSpace HG] [TopologicalSpace HK] [TopologicalSpace HP]
  {IG : ModelWithCorners ℝ EG HG} {IK : ModelWithCorners ℝ EK HK}
  {IP : ModelWithCorners ℝ EP HP}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [Group K] [TopologicalSpace K] [ChartedSpace HK K] [LieGroup IK ∞ K] [CompactSpace K]
  [Group P] [TopologicalSpace P] [ChartedSpace HP P] [LieGroup IP ∞ P] [CompactSpace P]

local instance originalNormalizedTransportFiniteDimensional :
    FiniteDimensional ℝ (GroupLieAlgebra IG G) :=
  inferInstanceAs (FiniteDimensional ℝ EG)

local instance originalNormalizedTransportRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
/-- The original normalized rank-one homomorphism and its actual rotation
are preserved by a continuous isomorphism of compact Lie groups. -/
theorem normalizedRootData_pullback_compact_equiv
    (e : P ≃ₜ* K) (i : K →* G)
    (a : LieSubalgebra ℝ (GroupLieAlgebra IG G)) [a.IsCartanSubalgebra]
    (θ : MulAut G) (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (α : a.root) (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G)
    (γ : ℝ → K)
    (hφ : IsNormalizedRootHom (IG := IG) (IC := IK) a i θ hθ hθi α φ)
    (hγ : IsNormalizedRootRotation (IG := IG) (IK := IK) i φ γ) :
    IsNormalizedRootHom (IG := IG) (IC := IP) a (i.comp e.toMulEquiv.toMonoidHom)
      θ hθ hθi α φ ∧
    IsNormalizedRootRotation (IG := IG) (IK := IP) (i.comp e.toMulEquiv.toMonoidHom)
      φ (fun t ↦ e.symm (γ t)) := by
  have he : ContMDiff IP IK ∞ e.toMulEquiv.toMonoidHom :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom _ e.continuous
  have hei : ContMDiff IK IP ∞ e.symm.toMulEquiv.toMonoidHom :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom _ e.symm.continuous
  have hrot : IsNormalizedRootRotation (IG := IG) (IK := IP)
      (i.comp e.toMulEquiv.toMonoidHom) φ (fun t ↦ e.symm (γ t)) := by
    refine ⟨hei.comp hγ.1, ?_, ?_, ?_⟩
    · simp only [hγ.2.1, map_one]
    · intro s t
      change e.symm (γ (s + t)) = e.symm (γ s) * e.symm (γ t)
      rw [hγ.2.2.1, map_mul]
    · have hcurve : (fun t : ℝ ↦ i.comp e.toMulEquiv.toMonoidHom (e.symm (γ t))) =
          (fun t : ℝ ↦ i (γ t)) := by
        funext t
        change i (e (e.symm (γ t))) = i (γ t)
        rw [e.apply_symm_apply]
      rw [hcurve]
      exact hγ.2.2.2
  have hi : ContMDiff IP IG ∞ (i.comp e.toMulEquiv.toMonoidHom) := hφ.1.comp he
  refine ⟨⟨hi, hφ.2.1, hφ.2.2.1, hφ.2.2.2.1, ?_, hφ.2.2.2.2.2⟩, hrot⟩
  exact ⟨rootCompactGenerator (I := IP) (fun t ↦ e.symm (γ t)) hrot.2.1,
    hrot.mfderiv_rootCompactGenerator hi⟩

end NormalizedData

section CartanOccurrence

variable {P K H U V Z : Type*} [Group P] [Group K] [Group H]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Z] [Module ℂ Z]

set_option backward.isDefEq.respectTransparency false in
/-- The contravariant Cartan intertwiner is transported on its actual
source carrier through the compact equivalence and the tensor equivalence. -/
def cartanIntertwiner_pullback_compact_equiv
    (e : P ≃* K) (τ : Representation ℂ K V) (π : Representation ℂ P U)
    (F : Representation.Equiv π (τ.comp e.toMonoidHom))
    (q : H →* K) (δ : Representation ℂ H Z) (f : IntertwiningMap (τ.comp q) δ) :
    IntertwiningMap (π.comp (e.symm.toMonoidHom.comp q)) δ where
  toLinearMap := f.toLinearMap.comp F.toLinearMap
  isIntertwining' h := by
    apply LinearMap.ext
    intro u
    have hF := F.toIntertwiningMap.isIntertwining _ _ (e.symm (q h)) u
    have hf := f.isIntertwining (τ.comp q) δ h (F u)
    change f (F (π (e.symm (q h)) u)) = δ h (f (F u))
    change F (π (e.symm (q h)) u) = τ (e (e.symm (q h))) (F u) at hF
    rw [e.apply_symm_apply] at hF
    exact (congrArg f hF).trans hf

/-- Transport through the compact tensor equivalence preserves nonzero
Cartan intertwiners. -/
theorem cartanIntertwiner_pullback_compact_equiv_ne_zero
    (e : P ≃* K) (τ : Representation ℂ K V) (π : Representation ℂ P U)
    (F : Representation.Equiv π (τ.comp e.toMonoidHom))
    (q : H →* K) (δ : Representation ℂ H Z)
    (f : IntertwiningMap (τ.comp q) δ) (hf : f ≠ 0) :
    cartanIntertwiner_pullback_compact_equiv e τ π F q δ f ≠ 0 := by
  intro hzero
  apply hf
  ext v
  obtain ⟨u, rfl⟩ := F.surjective v
  exact congrArg (fun g : IntertwiningMap (π.comp (e.symm.toMonoidHom.comp q)) δ ↦ g u) hzero

/-- The genuine central scalar is retained under the actual equivalence
with the external tensor action. -/
theorem scalar_neg_one_pullback_compact_equiv
    (e : P ≃* K) (τ : Representation ℂ K V) (π : Representation ℂ P U)
    (F : Representation.Equiv π (τ.comp e.toMonoidHom))
    (z : P) (w : K) (hz : e z = w) (hg : τ w = -1) : π z = -1 := by
  apply LinearMap.ext
  intro u
  apply F.injective
  have hF := F.toIntertwiningMap.isIntertwining _ _ z u
  change F (π z u) = τ (e z) (F u) at hF
  simpa only [hz, hg, LinearMap.neg_apply, Module.End.one_apply, map_neg,
    Representation.Equiv.toLinearEquiv_apply,
    Representation.Equiv.coe_toIntertwiningMap] using hF

end CartanOccurrence

section Product

open scoped SpecialOrthogonalCayley
attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} {L R K EK HK : Type*}
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  [Group K] [TopologicalSpace K] [ChartedSpace HK K] [LieGroup IK ∞ K]

local notation "Jₗ" => Fin (n + 2)
local notation "Jᵣ" => Fin (n + 1)
local notation "Sₗ" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so Jₗ ℝ)
local notation "Sᵣ" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so Jᵣ ℝ)
local notation "Iₗ" => 𝓘(ℝ, ↥Sₗ)
local notation "Iᵣ" => 𝓘(ℝ, ↥Sᵣ)

variable
  (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Unit ⊕ Fin (n + 1)) ℝ) L)
  (hpL : IsCoveringMap
    (CL.proj : L → Matrix.specialOrthogonalGroup (Unit ⊕ Fin (n + 1)) ℝ))
  (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) R)
  (hpR : IsCoveringMap (CR.proj : R → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))

/-- The original continuous compact-product equivalence is smooth in both
directions for the actual covering atlases and the original compact atlas. -/
theorem typeBOriginalCompactProduct_smooth (e : (L × R) ≃ₜ* K) :
    let CL' := typeBPositiveCoordinateCover CL
    let hpL' := typeBPositiveCoordinateCover_isCoveringMap CL hpL
    letI := typeACoveredCompactChartedSpace CL' hpL'
    letI := typeACoveredCompactLieGroup CL' hpL'
    letI := typeACoveredCompactChartedSpace CR hpR
    letI := typeACoveredCompactLieGroup CR hpR
    ContMDiff ((Iₗ).prod Iᵣ) IK ∞ e.toMulEquiv.toMonoidHom ∧
      ContMDiff IK ((Iₗ).prod Iᵣ) ∞ e.symm.toMulEquiv.toMonoidHom := by
  intro CL' hpL'
  letI := typeACoveredCompactChartedSpace CL' hpL'
  letI := typeACoveredCompactLieGroup CL' hpL'
  letI := typeACoveredCompactChartedSpace CR hpR
  letI := typeACoveredCompactLieGroup CR hpR
  exact ⟨TauCeti.Lie.contMDiff_of_continuous_monoidHom _ e.continuous,
    TauCeti.Lie.contMDiff_of_continuous_monoidHom _ e.symm.continuous⟩

set_option backward.isDefEq.respectTransparency false in
/-- An original irreducible smooth compact representation admits smooth
irreducible factors on the actual covering product. Its original root-level
bound is retained on those factors' external tensor product. -/
theorem exists_typeBOriginalCompactProduct_factors_with_level
    {A : Type*} (e : (L × R) ≃ₜ* K) (τ : FDRep ℂ K) [IsIrreducible τ.ρ]
    (hτ : IsSmoothFiniteRepresentation (I := IK) inferInstance τ.ρ)
    (γ : A → ℝ → K) (hγ : ∀ a, ContMDiff 𝓘(ℝ, ℝ) IK ∞ (γ a))
    (hγ0 : ∀ a, γ a 0 = 1) (c : ℝ)
    (hlevel : HasRepresentationLevelAtMost (I := IK) inferInstance τ.ρ hτ
      (fun a ↦ rootCompactGenerator (γ a) (hγ0 a)) c) :
    let CL' := typeBPositiveCoordinateCover CL
    let hpL' := typeBPositiveCoordinateCover_isCoveringMap CL hpL
    letI := typeACoveredCompactChartedSpace CL' hpL'
    letI := typeACoveredCompactLieGroup CL' hpL'
    letI := typeACoveredCompactChartedSpace CR hpR
    letI := typeACoveredCompactLieGroup CR hpR
    ∃ (ρ : FDRep ℂ L) (σ : FDRep ℂ R), IsIrreducible ρ.ρ ∧ IsIrreducible σ.ρ ∧
      IsSmoothFiniteRepresentation (I := Iₗ) inferInstance ρ.ρ ∧
      IsSmoothFiniteRepresentation (I := Iᵣ) inferInstance σ.ρ ∧
      let π := Representation.tprod (ρ.ρ.comp (MonoidHom.fst L R))
        (σ.ρ.comp (MonoidHom.snd L R))
      ∃ (F : Representation.Equiv π (τ.ρ.comp e.toMulEquiv.toMonoidHom))
        (hπ : IsSmoothFiniteRepresentation (I := (Iₗ).prod Iᵣ) inferInstance π),
        HasRepresentationLevelAtMost (I := (Iₗ).prod Iᵣ) inferInstance π hπ
          (fun a ↦ rootCompactGenerator (I := (Iₗ).prod Iᵣ)
            (fun t ↦ e.symm (γ a t)) (by simp [hγ0 a])) c := by
  intro CL' hpL'
  letI := typeACoveredCompactChartedSpace CL' hpL'
  letI := typeACoveredCompactLieGroup CL' hpL'
  letI := typeACoveredCompactChartedSpace CR hpR
  letI := typeACoveredCompactLieGroup CR hpR
  obtain ⟨he, hei⟩ := typeBOriginalCompactProduct_smooth (IK := IK) CL hpL CR hpR e
  let T : FDRep ℂ (L × R) := FDRep.of (τ.ρ.comp e.toMulEquiv.toMonoidHom)
  letI : IsIrreducible T.ρ :=
    (irreducible_comp_surjective_iff e.toMulEquiv.toMonoidHom e.surjective τ.ρ).mpr inferInstance
  have hT : IsSmoothFiniteRepresentation (I := (Iₗ).prod Iᵣ) inferInstance T.ρ :=
    hτ.comp e.toMulEquiv.toMonoidHom he
  obtain ⟨ρ, σ, hiρ, hiσ, hsρ, hsσ, ⟨F⟩⟩ :=
    exists_smooth_irreducible_externalTensorProduct_factors T hT
  let π := Representation.tprod (ρ.ρ.comp (MonoidHom.fst L R))
    (σ.ρ.comp (MonoidHom.snd L R))
  have hπ : IsSmoothFiniteRepresentation (I := (Iₗ).prod Iᵣ) inferInstance π :=
    isSmoothFiniteRepresentation_of_representationEquiv hT F.symm
  have hTlevel : HasRepresentationLevelAtMost (I := (Iₗ).prod Iᵣ) inferInstance T.ρ hT
      (fun a ↦ rootCompactGenerator (I := (Iₗ).prod Iᵣ)
        (fun t ↦ e.symm (γ a t)) (by simp [hγ0 a])) c :=
    hasRepresentationLevelAtMost_comp_of_restricted_rotations inferInstance τ.ρ hτ
      e.toMulEquiv.toMonoidHom he id γ (fun a t ↦ e.symm (γ a t))
      hγ (fun a ↦ hei.comp (hγ a)) hγ0 (fun a ↦ by simp [hγ0 a])
      (fun a t ↦ e.apply_symm_apply (γ a t)) c hlevel
  refine ⟨ρ, σ, hiρ, hiσ, hsρ, hsσ, F, hπ, ?_⟩
  exact (hasRepresentationLevelAtMost_iff_of_equiv inferInstance inferInstance π T.ρ
    hπ hT F _ c).mpr hTlevel

end Product

end Langlands.RealCoveringGroups
