import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviCoveredSeriesTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedPrincipalSeriesInducingEquiv
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviSelectedSphericalFactor
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitCentralPrincipalSeries
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLinearLeviSphericalRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviSplitFactorComponent
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalRestrictionClasses

/-! # The spherical constituent of a split Levi factor -/

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing


private theorem isUnitarizableDistinguishedConstituent_of_compactTypeEquiv
    {K L V U W : Type*} [Group K] [LieRing L] [LieAlgebra ℝ L]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ K V) (d : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (μ : Representation ℂ K U) (μ' : Representation ℂ K W)
    (e : Representation.Equiv μ μ') (h : IsUnitarizableDistinguishedConstituent π d μ) :
    IsUnitarizableDistinguishedConstituent π d μ' := by
  obtain ⟨P, N, hP, ⟨f, hf⟩, hU⟩ := h
  refine ⟨P, N, hP, ⟨f.comp e.symm.toIntertwiningMap, ?_⟩, hU⟩
  intro hz
  apply hf
  apply DFunLike.ext
  intro u
  change f u = 0
  have hu := DFunLike.congr_fun hz (e u)
  change f (e.symm (e u)) = 0 at hu
  simpa only [e.symm_apply_apply] using hu

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3500000 in
/-- Equivalent inducing and compact types give equivalent unitarizability
conditions for their distinguished normalized principal series constituents.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem normalizedPrincipalSeries_distinguished_unitarizable_iff_of_type_equivs
    {G E A V W U U' : Type*}
    [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [AddCommGroup A] [Module ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
    [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup U'] [Module ℂ U']
    (B K M : Subgroup G) (m : B →* M) (ℓ : B →* Multiplicative A)
    (δ : Representation ℂ M V) (δ' : Representation ℂ M W)
    (μ : Representation ℂ K U) (μ' : Representation ℂ K U')
    (eδ : Representation.Equiv δ δ') (eμ : Representation.Equiv μ μ')
    (r : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ) :
    let P := normalizedPrincipalSeries 𝓘(ℝ, E) B K m ℓ δ r ν
    let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
    let Q := normalizedPrincipalSeries 𝓘(ℝ, E) B K m ℓ δ' r ν
    let : AddCommGroup Q.toSubmodule := Submodule.addCommGroup (R := ℂ) Q.toSubmodule
    let dP := normalizedPrincipalSeriesLieAction 𝓘(ℝ, E) B K m ℓ δ r ν
    let dQ := normalizedPrincipalSeriesLieAction 𝓘(ℝ, E) B K m ℓ δ' r ν
    IsUnitarizableDistinguishedConstituent P.toRepresentation dP μ ↔
      IsUnitarizableDistinguishedConstituent Q.toRepresentation dQ μ' := by
  intro P instP Q instQ dP dQ
  let := instP
  let := instQ
  obtain ⟨T, _, hT⟩ :=
    exists_equiv_normalizedPrincipalSeries_of_inducing_equiv (E := E) B K M m ℓ δ δ' eδ r ν
  let L := GroupLieAlgebra 𝓘(ℝ, E) G
  have hcoeff : IsUnitarizableDistinguishedConstituent P.toRepresentation dP μ ↔
      IsUnitarizableDistinguishedConstituent Q.toRepresentation dQ μ :=
    isUnitarizableDistinguishedConstituent_iff_of_equiv
      P.toRepresentation dP Q.toRepresentation dQ (MulEquiv.refl K)
      (LieEquiv.refl : L ≃ₗ⁅ℝ⁆ L) (LieEquiv.refl : (ℂ ⊗[ℝ] L) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] L))
      (fun _ _ ↦ rfl) T hT μ
  exact hcoeff.trans
    ⟨isUnitarizableDistinguishedConstituent_of_compactTypeEquiv _ _ _ _ eμ,
      isUnitarizableDistinguishedConstituent_of_compactTypeEquiv _ _ _ _ eμ.symm⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4100000 in
/-- On a split central factor the selected coefficient has a trivial
compact extension. Its distinguished normalized constituent is
unitarizable precisely when the central parameter is purely imaginary.

Blueprint: unitary_shimura.split_central_character_unitarity
-/
theorem splitCentralPrincipalSeries_selectedCompact_and_unitarity_iff
    {G E EK A V J : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    (B K : Subgroup G) [Subsingleton K] [ChartedSpace EK K]
    [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
    (hB : Function.Surjective B.subtype)
    (m : B →* ↥(B ⊓ K)) (logA : G →* Multiplicative A)
    (hlog : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, A) ∞ (fun x : G ↦ (logA x).toAdd))
    (hD : Function.Surjective (mvfderiv 𝓘(ℝ, E) (fun x : G ↦ (logA x).toAdd) 1))
    (τ : Representation ℂ ↥(B ⊓ K) V) [Representation.IsIrreducible τ]
    (Z : J → GroupLieAlgebra 𝓘(ℝ, EK) K) (ν : A →ₗ[ℝ] ℂ) :
    let ℓ := logA.comp B.subtype
    let P := normalizedPrincipalSeries 𝓘(ℝ, E) B K m ℓ τ ∅ ν
    let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
    let dP := normalizedPrincipalSeriesLieAction 𝓘(ℝ, E) B K m ℓ τ ∅ ν
    let μ := Representation.trivial ℂ K V
    ∃ hμ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, EK)) inferInstance μ,
      μ.comp (Subgroup.inclusion inf_le_right) = τ ∧
      HasRepresentationLevelAtMost inferInstance μ hμ Z 0 ∧
      (IsUnitarizableDistinguishedConstituent P.toRepresentation dP μ ↔
        ∀ X : A, (ν X).re = 0) := by
  intro ℓ P instP dP μ
  let := instP
  let M := B ⊓ K
  let j : M →* K := Subgroup.inclusion inf_le_right
  let : Subsingleton M := (Subgroup.inclusion_injective inf_le_right :
    Function.Injective j).subsingleton
  let idM := MonoidHom.id M
  have hτ (x : M) : (τ.comp idM) x = 1 := by
    rw [Subsingleton.elim x 1, map_one]
  let e : Representation.IntertwiningMap τ (τ.comp idM) := (Representation.Equiv.refl τ).toIntertwiningMap
  have he : Function.Injective e := (Representation.Equiv.refl τ).injective
  obtain ⟨eτ⟩ := nonempty_trivialCartanEquiv_of_splitLeviCartan_embedding idM τ hτ τ e he
  obtain ⟨hμ, hres, _, ⟨eμ⟩, hlevel⟩ :=
    exists_sphericalCompact_extension_on_selectedCartan 𝓘(ℝ, EK) j idM τ hτ τ e he Z
  let μ₀ := Representation.trivial ℂ K ℂ
  let δ₀ := Representation.trivial ℂ M ℂ
  let mG : G →* M := 1
  have hm : mG.comp B.subtype = m := by
    apply MonoidHom.ext
    intro b
    exact Subsingleton.elim _ _
  have hK (k : K) : K.subtype k = 1 := congrArg K.subtype (Subsingleton.elim k 1)
  let U (σ : Representation ℂ B ℂ) : Prop :=
    let Q := smoothFiniteCoinducedSubrepresentation 𝓘(ℝ, E) K.subtype B.subtype σ
    let : AddCommGroup Q.toSubmodule := Submodule.addCommGroup (R := ℂ) Q.toSubmodule
    let dQ := differentiatedInducedAction (I := 𝓘(ℝ, E)) K.subtype B.subtype σ
    IsUnitarizableDistinguishedConstituent Q.toRepresentation dQ μ₀
  have hscalar : U ((normalizedInducingRepresentation mG logA δ₀ ∅ ν).comp B.subtype) ↔
      ∀ X : A, (ν X).re = 0 :=
    (splitCentralPrincipalSeries_distinguished_and_unitarity_iff_of_surjective
      𝓘(ℝ, E) 𝓘(ℝ, EK) B.subtype hB K.subtype hK mG logA hlog hD ν).2
  have hσ : (normalizedInducingRepresentation mG logA δ₀ ∅ ν).comp B.subtype =
      normalizedInducingRepresentation m ℓ δ₀ ∅ ν := by rw [← hm]; rfl
  have hcompare : IsUnitarizableDistinguishedConstituent P.toRepresentation dP μ ↔
      U (normalizedInducingRepresentation m ℓ δ₀ ∅ ν) :=
    normalizedPrincipalSeries_distinguished_unitarizable_iff_of_type_equivs
      (E := E) B K M m ℓ τ δ₀ μ μ₀ eτ.symm eμ.symm ∅ ν
  exact ⟨hμ, hres, hlevel, hcompare.trans ((Iff.of_eq (congrArg U hσ).symm).trans hscalar)⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- On a central product coordinate, the unitarizability test uses the
Borel logarithm and differential of that coordinate. The Borel inclusion
is onto and the compact subgroup is trivial.

Blueprint: unitary_shimura.split_central_character_unitarity
-/
theorem splitCentralPrincipalSeries_selectedCompact_and_unitarity_iff_of_borel_logarithm
    {G E EB EK A V J : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    (B K : Subgroup G) [ChartedSpace EB B] [LieGroup 𝓘(ℝ, EB) ∞ B]
    [Subsingleton K] [ChartedSpace EK K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
    (hB : Function.Surjective B.subtype)
    (m : B →* ↥(B ⊓ K)) (ℓ : B →* Multiplicative A)
    (hℓ : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun b ↦ (ℓ b).toAdd))
    (hD : Function.Surjective (mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, A) (fun b ↦ (ℓ b).toAdd) 1))
    (τ : Representation ℂ ↥(B ⊓ K) V) [Representation.IsIrreducible τ]
    (Z : J → GroupLieAlgebra 𝓘(ℝ, EK) K) (ν : A →ₗ[ℝ] ℂ) :
    let P := normalizedPrincipalSeries 𝓘(ℝ, E) B K m ℓ τ ∅ ν
    let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
    let dP := normalizedPrincipalSeriesLieAction 𝓘(ℝ, E) B K m ℓ τ ∅ ν
    let μ := Representation.trivial ℂ K V
    ∃ hμ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, EK)) (inferInstance : Module.Finite ℂ V) μ,
      μ.comp (Subgroup.inclusion inf_le_right) = τ ∧
      HasRepresentationLevelAtMost (inferInstance : Module.Finite ℂ V) μ hμ Z 0 ∧
      (IsUnitarizableDistinguishedConstituent P.toRepresentation dP μ ↔
        ∀ X : A, (ν X).re = 0) := by
  have hmem (x : G) : x ∈ B := by
    obtain ⟨b, rfl⟩ := hB x
    exact b.property
  let j : G →* B := (MonoidHom.id G).codRestrict B hmem
  let ℓG := ℓ.comp j
  let : CompleteSpace EB := FiniteDimensional.complete ℝ EB
  let : CompleteSpace A := FiniteDimensional.complete ℝ A
  have hj : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EB) ∞ j :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom j (continuous_id.subtype_mk _)
  have hi : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, E) ∞ B.subtype :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom B.subtype continuous_subtype_val
  have hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, A) ∞ (fun x : G ↦ (ℓG x).toAdd) := hℓ.comp hj
  have hlog : ℓG.comp B.subtype = ℓ :=
    MonoidHom.ext fun b ↦ congrArg ℓ (Subtype.ext rfl)
  have hsD : Function.Surjective (mvfderiv 𝓘(ℝ, E) (fun x : G ↦ (ℓG x).toAdd) 1) := by
    intro Y
    obtain ⟨X, hX⟩ := hD Y
    refine ⟨mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, E) B.subtype (1 : B) X, ?_⟩
    have hc :=
      mfderiv_comp_apply_of_eq (x := (1 : B)) (hs.mdifferentiableAt (by simp) (x := (1 : G)))
        (hi.mdifferentiableAt (by simp)) B.subtype.map_one X
    have heq : (fun x : G ↦ (ℓG x).toAdd) ∘ B.subtype = fun b : B ↦ (ℓ b).toAdd :=
      funext fun b ↦ congrArg Multiplicative.toAdd (DFunLike.congr_fun hlog b)
    rw [heq] at hc
    exact hc.symm.trans hX
  have h := splitCentralPrincipalSeries_selectedCompact_and_unitarity_iff
    (E := E) B K hB m ℓG hs hsD τ Z ν
  dsimp only at h
  rwa [hlog] at h

/-- Unitarizability of the spherical distinguished constituent of the
normalized principal series in the prescribed Borel coordinates.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
abbrev SphericalPrincipalSeriesUnitarizable
    {G F A M : Type*} [Group G] [Group M] [TopologicalSpace G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    [ChartedSpace F G] [LieGroup 𝓘(ℝ, F) ∞ G]
    [AddCommGroup A] [Module ℝ A]
    (B K : Subgroup G) (m : B →* M) (logA : B →* Multiplicative A)
    (roots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ) : Prop :=
  let δ := Representation.trivial ℂ M ℂ
  let P := normalizedPrincipalSeries 𝓘(ℝ, F) B K m logA δ roots ν
  letI : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
  IsUnitarizableDistinguishedConstituent
    (L := GroupLieAlgebra 𝓘(ℝ, F) G) P.toRepresentation
    (normalizedPrincipalSeriesLieAction 𝓘(ℝ, F) B K m logA δ roots ν)
    (Representation.trivial ℂ K ℂ)

/-- The scalar spherical inducing action is independent of the choice
of finite Cartan retraction.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem sphericalPrincipalSeriesUnitarizable_iff_of_retraction
    {G F A M M' : Type*} [Group G] [Group M] [Group M'] [TopologicalSpace G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    [ChartedSpace F G] [LieGroup 𝓘(ℝ, F) ∞ G]
    [AddCommGroup A] [Module ℝ A]
    (B K : Subgroup G) (m : B →* M) (m' : B →* M') (logA : B →* Multiplicative A)
    (roots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ) :
    SphericalPrincipalSeriesUnitarizable (F := F) B K m logA roots ν ↔
      SphericalPrincipalSeriesUnitarizable (F := F) B K m' logA roots ν :=
  Iff.rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4300000 in
attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup in
/-- On a split pullback, an irreducible genuine Cartan coefficient trivial
on the section extends, up to equivalence, by the sign of the split
kernel. The distinguished constituent of the full covering group has
the spherical unitarity criterion of its original identity component.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem splitLeviFactor_extendCartan_and_unitarity_iff
    {G E F EB EK A V : Type*}
    [Group G] [TopologicalSpace G] [ConnectedSpace G]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [CompleteSpace F]
    [ChartedSpace F E] [LieGroup 𝓘(ℝ, F) ∞ E]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    (D : RealCoveringGroup.AlgebraicDoubleCover G E)
    (hD : IsLocalHomeomorph (D.proj : E → G))
    (s : G →* E) (hs : Continuous s) (hps : D.proj.comp s = MonoidHom.id G)
    (B K : Subgroup G) (hsq : ∀ x : ↥(B ⊓ K), x ^ 2 = 1) :
    let BE := D.preimage B
    let KE := D.preimage K
    let M := BE ⊓ KE
    let S := Subgroup.connectedComponentOfOne E
    let : LocallyConnectedSpace E := ChartedSpace.locallyConnectedSpace F E
    let : Fact (IsOpen (S : Set E)) := ⟨isOpen_connectedComponent⟩
    let B₀ := BE.comap S.subtype
    let K₀ := KE.comap S.subtype
    let qB := S.subtype.subgroupComap BE
    let qM : ↥(B₀ ⊓ K₀) →* M := S.subtype.subgroupComap M
    let z : M := (preimageCover D (B ⊓ K)).z
    ∀ [Finite M] [CompactSpace KE]
      [ChartedSpace EB BE] [LieGroup 𝓘(ℝ, EB) ∞ BE]
      [ChartedSpace EK KE] [LieGroup 𝓘(ℝ, EK) ∞ KE]
      (m : BE →* M) [ConnectedSpace m.ker],
      Continuous m → (∀ x : M, m (Subgroup.inclusion inf_le_left x) = x) →
    ∀ (m₀ : B₀ →* ↥(B₀ ⊓ K₀)), qM.comp m₀ = m.comp qB →
    ∀ (ℓ : BE →* Multiplicative A),
      ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun b ↦ (ℓ b).toAdd) →
    ∀ (b : E → BE) (k : E → KE), (∀ x, (b x : E) * (k x : E) = x) →
      ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, EB) ∞ b → ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, EK) ∞ k →
    ∀ (τ : Representation ℂ M V) [Representation.IsIrreducible τ],
      τ z = -1 → (∀ x : M, (x : E) ∈ S → τ x = 1) →
    ∀ (roots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ),
    let P := normalizedPrincipalSeries 𝓘(ℝ, F) BE KE m ℓ τ roots ν
    let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
    let dP := normalizedPrincipalSeriesLieAction 𝓘(ℝ, F) BE KE m ℓ τ roots ν
    let τ₀ := Representation.trivial ℂ ↥(B₀ ⊓ K₀) ℂ
    let Q := normalizedPrincipalSeries 𝓘(ℝ, F) B₀ K₀ m₀ (ℓ.comp qB) τ₀ roots ν
    let : AddCommGroup Q.toSubmodule := Submodule.addCommGroup (R := ℂ) Q.toSubmodule
    let dQ := normalizedPrincipalSeriesLieAction 𝓘(ℝ, F) B₀ K₀ m₀ (ℓ.comp qB) τ₀ roots ν
    ∃ μ : Representation ℂ KE V,
      μ.comp (Subgroup.inclusion inf_le_right) = τ ∧
      (IsUnitarizableDistinguishedConstituent P.toRepresentation dP μ ↔
        IsUnitarizableDistinguishedConstituent Q.toRepresentation dQ
          (Representation.trivial ℂ K₀ ℂ)) ∧
      (∀ [ChartedSpace F G] [LieGroup 𝓘(ℝ, F) ∞ G] [DiscreteTopology ↥(B ⊓ K)]
        [m₀_connected : ConnectedSpace m₀.ker] (mG : B →* ↥(B ⊓ K)), Continuous mG →
        (∀ x, mG (Subgroup.inclusion inf_le_left x) = x) →
        ∀ logG : B →* Multiplicative A,
        (ℓ.comp qB = logG.comp ((D.proj.comp S.subtype).subgroupComap B)) →
        (IsUnitarizableDistinguishedConstituent P.toRepresentation dP μ ↔
          SphericalPrincipalSeriesUnitarizable (F := F) B K mG logG roots ν)) := by
  classical
  intro BE KE M S hLC hS B₀ K₀ qB qM z _ _ _ _ _ _ m _ hm hret m₀ hm₀ ℓ hℓ
    b k hBK hb hk τ _ hz hτ roots ν P addP dP τ₀ Q addQ dQ
  let := hLC
  let := hS
  let := addP
  let := addQ
  obtain ⟨u, hu, _⟩ := exists_topologicalMulEquiv_connectedComponent_of_cover_section D.proj hD s hs hps
  have hpoint (x : G) : D.proj (s x) = x := DFunLike.congr_fun hps x
  have hsection (x : G) : (u x : E) = s x := DFunLike.congr_fun hu x
  have hsS (x : G) : s x ∈ S := hsection x ▸ (u x).property
  let r (x : E) := x * (s (D.proj x))⁻¹
  have hrp (x : E) : D.proj (r x) = 1 := by
    change D.proj (x * (s (D.proj x))⁻¹) = 1
    rw [map_mul, map_inv, hpoint, mul_inv_cancel]
  have hr (x : E) : r x = 1 ∨ r x = D.z := (D.kernel_iff (r x)).mp (hrp x)
  have hrc (x y : E) : r x * y = y * r x := by
    rcases hr x with hx | hx
    · rw [hx, one_mul, mul_one]
    · rw [hx, D.z_central]
  have hmul (x y : E) : r (x * y) = r x * r y := by
    calc
      r (x * y) = x * r y * (s (D.proj x))⁻¹ := by
        simp only [r, map_mul, mul_inv_rev, mul_assoc]
      _ = r x * r y := by simp only [mul_assoc, hrc y ((s (D.proj x))⁻¹), r]
  have hrs (x : G) : r (s x) = 1 := by change s x * (s (D.proj (s x)))⁻¹ = 1; rw [hpoint, mul_inv_cancel]
  have hdec (x : E) : r x * s (D.proj x) = x := by simp [r]
  let ε : Representation ℂ E ℂ :=
    { toFun := fun x ↦ if r x = 1 then 1 else -1
      map_one' := by change (if r 1 = 1 then 1 else -1) = 1; simp [r]
      map_mul' := fun x y ↦ by
        change (if r (x * y) = 1 then 1 else -1) =
          (if r x = 1 then 1 else -1) * (if r y = 1 then 1 else -1)
        rw [hmul]
        rcases hr x with hx | hx <;> rcases hr y with hy | hy <;>
          simp [hx, hy, D.z_ne_one, D.z_mul_z] }
  let μ := ε.comp KE.subtype
  let iM : M →* KE := Subgroup.inclusion inf_le_right
  have hrM (x : E) : r x ∈ M := by
    change D.proj (r x) ∈ B ∧ D.proj (r x) ∈ K
    rw [hrp]
    exact ⟨B.one_mem, K.one_mem⟩
  let rM : E →* M :=
    { toFun := fun x ↦ ⟨r x, hrM x⟩
      map_one' := Subtype.ext (by simp [r])
      map_mul' := fun x y ↦ Subtype.ext (hmul x y) }
  let η : Representation ℂ KE V := τ.comp (rM.comp KE.subtype)
  have hCartanRetr (x : M) : τ x = τ (rM x) := by
    let y : M := ⟨s (D.proj x), by
      change D.proj (s (D.proj x)) ∈ B ∧ D.proj (s (D.proj x)) ∈ K
      rw [hpoint]
      exact x.property⟩
    calc
      τ x = τ (rM x * y) := congrArg τ (Subtype.ext (hdec x)).symm
      _ = τ (rM x) := by rw [map_mul, hτ y (hsS _), mul_one]
  have hηres : η.comp iM = τ :=
    MonoidHom.ext fun x ↦ (hCartanRetr x).symm
  have hCartanAction (x : M) : τ x = (if r (x : E) = 1 then 1 else -1) := by
    rw [hCartanRetr x]
    rcases hr (x : E) with h | h
    · rw [if_pos h, show rM x = 1 from Subtype.ext h, map_one]
    · rw [if_neg (fun hc ↦ D.z_ne_one (h.symm.trans hc)),
        show rM x = z from Subtype.ext h, hz]
  let : Nontrivial τ.asModule := IsSimpleModule.nontrivial (MonoidAlgebra ℂ M) τ.asModule
  let : Nontrivial V := τ.asModuleEquiv.symm.toEquiv.nontrivial
  obtain ⟨w, hw⟩ := exists_ne (0 : V)
  let a : Representation.IntertwiningMap (μ.comp iM) τ :=
    ⟨LinearMap.id.smulRight w, fun x ↦ by
      change (LinearMap.id.smulRight w).comp (ε (x : E)) =
        (τ x).comp (LinearMap.id.smulRight w)
      rw [hCartanAction]
      by_cases hx : r (x : E) = 1 <;> simp [ε, hx, Module.End.one_eq_id]⟩
  have ha : a ≠ 0 := by
    intro h
    have he : (1 : ℂ) • w = 0 := DFunLike.congr_fun h 1
    exact hw (one_smul ℂ w ▸ he)
  let eτ := a.ofBijective ⟨smul_left_injective ℂ hw,
    (Representation.IsIrreducible.surjective_or_eq_zero a).resolve_right ha⟩
  have hεr (x : E) : ε (r x) = ε x := by
    have hidem : r (r x) = r x := by
      change r x * (s (D.proj (r x)))⁻¹ = r x
      rw [hrp, map_one, inv_one, mul_one]
    change (if r (r x) = 1 then 1 else -1) = (if r x = 1 then 1 else -1)
    rw [hidem]
  let eη : Representation.Equiv μ η :=
    .mk eτ.toLinearEquiv fun x ↦ by
      change eτ.toLinearEquiv.toLinearMap.comp (ε (x : E)) =
        (τ (rM (x : E))).comp eτ.toLinearEquiv.toLinearMap
      rw [← hεr (x : E)]
      exact eτ.toIntertwiningMap.isIntertwining' (rM (x : E))
  have hμS (x : S.comap KE.subtype) : μ (x : KE) = 1 := by
    obtain ⟨y, hy⟩ := u.surjective (⟨((x : KE) : E), x.property⟩ : S)
    have h : s y = ((x : KE) : E) := (hsection y).symm.trans (congrArg Subtype.val hy)
    change ε ((x : KE) : E) = 1
    rw [← h]
    simp [ε, hrs]
  have hMeet (x : E) : ∃ v : M, (v : E) ∈ connectedComponent x := by
    refine ⟨⟨r x, hrM x⟩, ?_⟩
    change r x ∈ connectedComponent x
    have ht := (continuous_const_mul (r x)).mapsTo_connectedComponent (1 : E) (hsS (D.proj x))
    change r x * s (D.proj x) ∈ connectedComponent (r x * 1) at ht
    rw [hdec, mul_one] at ht
    rw [← connectedComponent_eq ht]
    exact mem_connectedComponent
  have hSq (x : M) : x ^ 2 = 1 := by
    apply Subtype.ext
    change (x : E) ^ 2 = 1
    have hpSq : D.proj (x : E) ^ 2 = 1 :=
      congrArg Subtype.val (hsq ⟨D.proj (x : E), x.property⟩)
    have hsSq : s (D.proj (x : E)) ^ 2 = 1 := by rw [← map_pow, hpSq, map_one]
    have hc : Commute (r (x : E)) (s (D.proj (x : E))) := hrc _ _
    rw [← hdec (x : E), hc.mul_pow, hsSq, mul_one]
    rcases hr (x : E) with h | h
    · rw [h, one_pow]
    · rw [h, pow_two, D.z_mul_z]
  have hU := (Set.ext_iff.mp
    (factorComplementarySeries_eq_spherical_of_connected_inducing_maps
      BE KE hSq hMeet m hm hret ℓ hℓ b k hBK hb hk μ hμS roots m₀ hm₀)) ν
  have hE := normalizedPrincipalSeries_distinguished_unitarizable_iff_of_type_equivs
    (E := F) BE KE M m ℓ (μ.comp iM) τ μ η eτ eη roots ν
  have hcompare := hE.symm.trans hU
  refine ⟨η, hηres, hcompare, ?_⟩
  intro _ _ _ hm₀_connected mG hmG hG logG hlogG
  let p := D.proj.comp S.subtype
  have he (x : S) : u.symm x = p x := by
    obtain ⟨y, rfl⟩ := u.surjective x
    change u.symm (u y) = D.proj (u y : E)
    rw [u.symm_apply_apply, hsection, hpoint]
  have hretS (x : ↥(B₀ ⊓ K₀)) : m₀ (Subgroup.inclusion inf_le_left x) = x := by
    apply Subtype.ext
    apply Subtype.ext
    have h := DFunLike.congr_fun hm₀ (Subgroup.inclusion inf_le_left x)
    exact congrArg (fun z : M ↦ (z : E)) (h.trans (hret (qM x)))
  let q := MonoidHom.id G
  let : DiscreteTopology ((B ⊓ K).comap q) := inferInstanceAs (DiscreteTopology ↥(B ⊓ K))
  have hbase := @normalizedPrincipalSeries_distinguished_unitarizable_iff_of_coveringEquiv G S G F F A ℂ ℂ
    inferInstance inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance
    p q u.symm he (B ⊓ K) B K inf_le_left inferInstance
    m₀ mG hm₀_connected hmG (MonoidHom.ext hretS) (MonoidHom.ext hG)
    logG τ₀ roots ν (Representation.trivial ℂ K ℂ)
  let sphericalTest (logQ : B₀ →* Multiplicative A) : Prop :=
    let Q := normalizedPrincipalSeries 𝓘(ℝ, F) B₀ K₀ m₀ logQ τ₀ roots ν
    letI : AddCommGroup Q.toSubmodule := Submodule.addCommGroup (R := ℂ) Q.toSubmodule
    IsUnitarizableDistinguishedConstituent Q.toRepresentation
      (normalizedPrincipalSeriesLieAction 𝓘(ℝ, F) B₀ K₀ m₀ logQ τ₀ roots ν)
      (Representation.trivial ℂ K₀ ℂ)
  refine hcompare.trans ?_
  change sphericalTest (ℓ.comp qB) ↔ _
  rw [hlogG]
  exact hbase

end Langlands.RealCoveringGroups
