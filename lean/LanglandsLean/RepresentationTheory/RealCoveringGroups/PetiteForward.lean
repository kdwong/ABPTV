import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteNormalizerNecessity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteCartanConstituents
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteMultiplicityComparison

/-! # Restriction of genuine petite compact types -/

noncomputable section

open scoped ContDiff Manifold TensorProduct
open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

variable {EG HG G E : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [CompleteSpace EG] [FiniteDimensional ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
  {C : RealCoveringGroup.AlgebraicDoubleCover G E} {B : Subgroup G}
  {θ : MulAut G} {hθ : ContMDiff IG IG ∞ θ} {hθi : ContMDiff IG IG ∞ θ.symm}
  {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}

local notation "K̃[" c "," t "]" =>
  RealCoveringGroup.AlgebraicDoubleCover.preimage c (cartanFixedSubgroup t)

variable [ChartedSpace HK K̃[C, θ]] [LieGroup IK ∞ K̃[C, θ]]
  [IK.Boundaryless] [BoundarylessManifold IK K̃[C, θ]] [CompactSpace K̃[C, θ]] [ConnectedSpace K̃[C, θ]]
  {EA HA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [CompleteSpace EA]
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  [ChartedSpace HA (borelThetaIntersection θ B)] [LieGroup IA ∞ (borelThetaIntersection θ B)]

local instance : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local instance : FiniteDimensional ℝ (GroupLieAlgebra IG G) := by
  change FiniteDimensional ℝ EG
  infer_instance

variable [IsKilling ℝ (GroupLieAlgebra IG G)]
  {a : LieSubalgebra ℝ (GroupLieAlgebra IG G)} [a.IsCartanSubalgebra]
  [IsTriangularizable ℝ a (GroupLieAlgebra IG G)] [(IsKilling.rootSystem a).IsNotG2]
  {φ : a.root → (SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G)}
  {γ : a.root → ℝ → K̃[C, θ]}
  (hR : IsNormalizedRootFamily (IG := IG) (IK := IK) (IA := IA)
    C B (cartanFixedSubgroup θ) (compactCartanIntersection θ B) θ hθ hθi a φ γ)

open RootPairing

local notation "Kₜ" => K̃[C, θ]
local notation "Q" => IsKilling.rootSystem a
local notation "𝔨" => GroupLieAlgebra IK Kₜ

open scoped MonoidAlgebra
set_option quotPrecheck false

local notation "Ac" => C.preimage (borelThetaIntersection θ B)
local notation "Mc" => C.preimage (compactCartanIntersection θ B)
local notation "N" => Kₜ ⊓ Subgroup.normalizer (Ac : Set E)
local notation "D" => (Ac).subgroupOf N
local notation "iM" => coveredCartanInclusion hR
local notation "iN" => Subgroup.inclusion (inf_le_left : N ≤ Kₜ)

local instance petiteClassificationRealModule {H : Type*} [Group H] (V : FDRep ℂ H) :
    Module ℝ V := Module.restrictScalars ℝ ℂ V
local instance petiteClassificationScalarTower {H : Type*} [Group H] (V : FDRep ℂ H) :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3500000 in
/-- Every genuine petite compact type restricts irreducibly to the compact
normalizer and isotypically to the compact Cartan. Its Weyl multiplicity
representation is the dual of the Weyl factor in the tensor restriction.

Blueprint: unitary_shimura.petite_rank_two_relations
-/
theorem exists_petite_normalizerTensor_equiv_of_petite
    [Finite Mc] [HasCentralRadical ℝ (GroupLieAlgebra IG G)]
    (hp : IsCoveringMap (C.proj : E → G))
    (hi : ContMDiff IK IG ∞ (C.proj.comp (Kₜ).subtype))
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi (h : GroupLieAlgebra IG G) = -h)
    {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (ρ : G →* Rˣ) (hρ : ContMDiff IG 𝓘(ℝ, R) ∞ ρ) (hρi : Function.Injective ρ)
    (form : (Q).RootPositiveForm ℤ) (hlen : ∀ α β, form.rootLength α = form.rootLength β)
    (b : (Q).Base)
    (hZ : ∀ α, γ α (2 * Real.pi) = (preimageCover C (cartanFixedSubgroup θ)).z)
    (hperiod : ∀ α, γ α (4 * Real.pi) = 1)
    (q : a.root → ↥N) (hq : ∀ α, iN (q α) = γ α (Real.pi / 2))
    (w : ↥N ⧸ D ≃* (Q).weylGroup)
    (hw : ∀ α, w (QuotientGroup.mk (q α)) = weylGroup.ofIdx Q α)
    (hHalf : ∀ (δ : FDRep ℂ Mc), IsPseudosphericalMType hR δ.ρ →
      ∃ (μ₀ : Representation ℂ Kₜ δ) (hs : IsSmoothFiniteRepresentation (I := IK) inferInstance μ₀),
        μ₀.comp iM = δ.ρ ∧ HasRepresentationLevelAtMost _ μ₀ hs (compactRootVectors hR) (1 / 2))
    (μ : FDRep ℂ Kₜ)
    (hs : IsSmoothFiniteRepresentation (I := IK) inferInstance μ.ρ)
    (hg : (preimageCover C (cartanFixedSubgroup θ)).IsGenuine μ.ρ)
    (hμ : Representation.IsIrreducible μ.ρ)
    (hlev : HasRepresentationLevelAtMost _ μ.ρ hs (compactRootVectors hR) 2) :
    Representation.IsIrreducible (μ.ρ.comp iN) ∧
    ∃ (δ : FDRep ℂ Mc) (σ : FDRep ℂ (Q).weylGroup),
      IsPseudosphericalMType hR δ.ρ ∧ (preimageCover C (compactCartanIntersection θ B)).IsGenuine δ.ρ ∧
      Representation.IsIrreducible σ.ρ ∧ IsPetiteWeylRepresentation Q b σ.ρ ∧
      IsIsotypicOfType ℂ[Mc] (Representation.asModule (μ.ρ.comp iM))
        (Representation.asModule δ.ρ) ∧
      ∃ (μ₀ : Representation ℂ Kₜ δ) (hs₀ : IsSmoothFiniteRepresentation (I := IK) inferInstance μ₀)
        (hδ : μ₀.comp iM = δ.ρ),
        HasRepresentationLevelAtMost _ μ₀ hs₀ (compactRootVectors hR) (1 / 2) ∧
        Nonempty ((normalizerTensorRepresentation D (μ₀.comp iN) (σ.ρ.comp w.toMonoidHom)).Equiv
          (μ.ρ.comp iN)) ∧
        Nonempty ((compactMultiplicityRepresentation (A := Ac) (K := Kₜ) (μ := μ.ρ) hδ).Equiv
          ((Representation.dual σ.ρ).comp w.toMonoidHom)) := by
  classical
  let := hμ
  let τ := μ.ρ.comp iN
  let m := μ.ρ.comp iM
  have hgZ (α : a.root) : μ.ρ (γ α (2 * Real.pi)) = -1 := by
    rw [hZ]
    exact LinearMap.ext hg
  have hgen : Subgroup.closure (Set.range fun p : a.root × ℝ ↦ γ p.1 p.2) = ⊤ := by
    rw [closure_compactRootRotations_eq_connectedComponentOfOne hR hp hi ha]
    apply SetLike.coe_injective
    exact PreconnectedSpace.connectedComponent_eq_univ _
  have hγ (α : a.root) := (hR.2.2.2.2.2 α).2.1
  have ht : Representation.IsIrreducible τ :=
    isIrreducible_comp_of_genuine_petite_quarter_rotations inferInstance μ.ρ hs γ
      (fun i ↦ (hγ i).1) (fun i ↦ (hγ i).2.1) (fun i ↦ (hγ i).2.2.1)
      hperiod hgZ hlev.2 hgen iN (fun i ↦ ⟨q i, hq i⟩)
  let := ht
  let : Nontrivial (Representation.asModule μ.ρ) :=
    IsSimpleModule.nontrivial ℂ[Kₜ] (Representation.asModule μ.ρ)
  let : Nontrivial μ := (Representation.asModuleEquiv μ.ρ).symm.toEquiv.nontrivial
  obtain ⟨δ, u, hδirr, hu⟩ := exists_irreducible_fdRep_intertwiner_of_finite m
  let := hδirr
  have hgδ : (preimageCover C (compactCartanIntersection θ B)).IsGenuine δ.ρ := by
    intro v
    apply hu
    change u (δ.ρ (preimageCover C (compactCartanIntersection θ B)).z v) = u (-v)
    rw [u.isIntertwining, map_neg]
    exact hg (u v)
  have hmsq (α : a.root) :
      prescribedRootElements hR α ^ 2 = (preimageCover C (compactCartanIntersection θ B)).z := by
    apply Subtype.ext
    rw [pow_two]
    change (γ α Real.pi : E) * (γ α Real.pi : E) = C.z
    have h := congrArg Subtype.val ((hγ α).2.2.1 Real.pi Real.pi)
    rw [← two_mul, hZ] at h
    exact (show (C.z : E) = (γ α Real.pi : E) * (γ α Real.pi : E) from h).symm
  have hδp : IsPseudosphericalMType hR δ.ρ :=
    ⟨hδirr, fun α ↦ genuine_not_hasEigenvalue_neg_one _ _ hgδ _ (hmsq α)⟩
  obtain ⟨μ₀, hs₀, hδ, hlev₀⟩ := hHalf δ hδp
  have hg₀ : (preimageCover C (cartanFixedSubgroup θ)).IsGenuine μ₀ := by
    intro v
    exact (DFunLike.congr_fun (DFunLike.congr_fun hδ _) v).trans (hgδ v)
  let τ₀ := μ₀.comp iN
  let d : D ≃* Mc := (normalizerCartanIntersectionEquiv Ac Kₜ).trans
    (MulEquiv.subgroupCongr (inf_comm Kₜ Ac))
  let : Finite D := Finite.of_equiv Mc d.symm.toEquiv
  have hδ' : τ₀.comp (D).subtype = δ.ρ.comp d.toMonoidHom := by
    rw [← hδ]
    rfl
  let : Representation.IsIrreducible (τ₀.comp (D).subtype) := by
    rw [hδ']
    exact (irreducible_comp_surjective_iff _ d.surjective δ.ρ).mpr hδirr
  let u' : Representation.IntertwiningMap (τ₀.comp (D).subtype) (τ.comp (D).subtype) :=
    ⟨u.toLinearMap, fun x ↦ by
      rw [hδ']
      exact u.isIntertwining' (d x)⟩
  let σQ := normalizerMultiplicityRepresentation D τ₀ τ
  let σ := σQ.comp w.symm.toMonoidHom
  have hσQ : Representation.IsIrreducible σQ :=
    normalizerMultiplicity_irreducible_of_contains D τ₀ τ u' hu
  have hσ : Representation.IsIrreducible σ :=
    (irreducible_comp_surjective_iff _ w.symm.surjective σQ).mpr hσQ
  have hσw : σ.comp w.toMonoidHom = σQ := by
    apply DFunLike.ext
    intro x
    change σQ (w.symm (w x)) = σQ x
    rw [w.symm_apply_apply]
  let ev₀ := normalizerMultiplicityEvaluationEquiv_of_finite D τ₀ τ u' hu
  let ev : (normalizerTensorRepresentation D τ₀ (σ.comp w.toMonoidHom)).Equiv τ :=
    Representation.Equiv.mk ev₀.toLinearEquiv (by
      intro g
      rw [hσw]
      exact ev₀.toIntertwiningMap.isIntertwining' g)
  let V := NormalizerMultiplicity D τ₀ τ
  let T := V ⊗[ℂ] (δ : Type)
  let : Module ℝ T := Module.restrictScalars ℝ ℂ T
  let : IsScalarTower ℝ ℂ T := IsScalarTower.restrictScalars ℝ ℂ T
  let ν : Representation ℂ Kₜ T :=
    ev.toLinearEquiv.symm.conjRingEquiv.toMonoidHom.comp μ.ρ
  let e : Representation.Equiv μ.ρ ν :=
    Representation.Equiv.mk ev.toLinearEquiv.symm (by
      intro g
      apply LinearMap.ext
      intro v
      change ev.symm (μ.ρ g v) = ev.symm (μ.ρ g (ev (ev.symm v)))
      rw [ev.apply_symm_apply])
  have hν : ν.comp iN = normalizerTensorRepresentation D τ₀ (σ.comp w.toMonoidHom) := by
    apply DFunLike.ext
    intro g
    apply LinearMap.ext
    intro v
    apply ev.injective
    change ev (ev.symm (τ g (ev v))) = ev (normalizerTensorRepresentation D τ₀ (σ.comp w.toMonoidHom) g v)
    rw [ev.apply_symm_apply]
    exact (ev.toIntertwiningMap.isIntertwining _ _ g v).symm
  have hsν : IsSmoothFiniteRepresentation (I := IK) (inferInstance : Module.Finite ℂ T) ν :=
    isSmoothFiniteRepresentation_of_representationEquiv (V := T) hs e
  have hgν : (preimageCover C (cartanFixedSubgroup θ)).IsGenuine (V := T) ν := by
    intro v
    change ev.symm (μ.ρ (preimageCover C (cartanFixedSubgroup θ)).z (ev v)) = -v
    rw [hg, map_neg, ev.symm_apply_apply]
  have hlevν := (hasRepresentationLevelAtMost_iff_of_equiv _ _ _ _ hs hsν e (compactRootVectors hR) 2).mp hlev
  let : Nontrivial (Representation.asModule δ.ρ) :=
    IsSimpleModule.nontrivial ℂ[Mc] (Representation.asModule δ.ρ)
  let : Nontrivial δ := (Representation.asModuleEquiv δ.ρ).symm.toEquiv.nontrivial
  have hpσ : IsPetiteWeylRepresentation Q b σ :=
    isPetiteWeylRepresentation_of_petite_normalizerTensor_extension hR hp hi ha ρ hρ hρi
      form hlen b hZ hperiod D iN q hq w hw σ μ₀ hs₀ hg₀ hlev₀ ν hsν hgν hlevν hν
  refine ⟨ht, δ, FDRep.of σ, hδp, hgδ, hσ, hpσ, ?_, μ₀, hs₀, hδ, hlev₀, ⟨ev⟩, ?_⟩
  · apply isotypic_of_multiplicityEvaluation_surjective δ.ρ m
    intro v
    obtain ⟨x, rfl⟩ := ev₀.toLinearEquiv.surjective v
    refine TensorProduct.induction_on x ?_ ?_ ?_
    · exact ⟨0, ((multiplicityEvaluation δ.ρ m).map_zero).trans ev₀.toLinearEquiv.map_zero.symm⟩
    · intro l y
      let f := normalizerMultiplicityEquivHom D τ₀ τ l
      let f' : Representation.IntertwiningMap δ.ρ m := ⟨f.toLinearMap, fun z ↦ by
        have hz := f.isIntertwining' (d.symm z)
        have hz' : (τ₀.comp (D).subtype) (d.symm z) = δ.ρ z := by
          rw [hδ', MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, d.apply_symm_apply]
        exact (congrArg (f.toLinearMap.comp) hz').symm.trans hz⟩
      refine ⟨f' ⊗ₜ[ℂ] y, ?_⟩
      rfl
    · intro x y hx hy
      obtain ⟨u, hu⟩ := hx
      obtain ⟨v, hv⟩ := hy
      exact ⟨u + v, by rw [map_add, hu, hv, ev₀.toLinearEquiv.map_add]⟩
  · let : Finite ↥(Ac ⊓ Kₜ) := inferInstanceAs (Finite Mc)
    have he : Representation.dual (σ.comp w.toMonoidHom) =
        (Representation.dual σ).comp w.toMonoidHom := by
      apply DFunLike.ext
      intro g
      rw [Representation.dual_apply]
      change Module.Dual.transpose (σ (w g⁻¹)) = (Representation.dual σ) (w g)
      rw [Representation.dual_apply, map_inv]
    simpa only [he, FDRep.of_ρ'] using
      nonempty_compactMultiplicity_equiv_dual_of_tensor hδ (σ.comp w.toMonoidHom) ev

end Langlands.RealCoveringGroups

