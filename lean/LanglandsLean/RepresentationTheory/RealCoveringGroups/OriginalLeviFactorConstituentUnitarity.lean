import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviGenuineSeriesTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductCompactOccurrence

/-! # The distinguished constituent on a full original simple factor -/

noncomputable section

open LieAlgebra LieModule RealCoveringGroup Representation
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local instance originalLeviFactorConstituent_minSmoothness : ENat.LEInfty (minSmoothness ℝ 3) :=
  ⟨by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩

local instance originalLeviFactorConstituent_finiteDimensional {F H : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group H] [TopologicalSpace H] [ChartedSpace F H] :
    FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, F) H) :=
  inferInstanceAs (FiniteDimensional ℝ F)

/-- The second projection on a full factor pullback restricts to
the inverse image of each ambient subgroup.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
def doubleCoverPullbackPreimageToAmbient
    {G X H : Type*} [Group G] [Group X] [Group H]
    (C : AlgebraicDoubleCover G X) (f : H →* G) (B : Subgroup G) :
    (doubleCoverPullback C f).preimage (B.comap f) →* C.preimage B :=
  ((doubleCoverPullbackToTotal C f).comp ((doubleCoverPullback C f).preimage (B.comap f)).subtype).codRestrict _
    (fun x ↦ by
      change C.proj x.val.val.2 ∈ B
      rw [← x.val.property]
      exact x.property)

/-- The full compact coefficient of a nonsplit factor retains its
normalized rotations, genuine central sign, and Cartan endpoint
condition.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
abbrev OriginalLeviFullCompactData
    {H Q EK I V : Type*} [Group H] [Group Q] [TopologicalSpace Q]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    (D : AlgebraicDoubleCover H Q) (B K : Subgroup H) (r : I → ℝ → H)
    (σ : Representation ℂ (D.preimage (B ⊓ K)) V)
    (η : Representation ℂ (D.preimage K) V) : Prop :=
  σ (preimageCover D (B ⊓ K)).z = -1 ∧
  ∃ cl : ChartedSpace EK (D.preimage K), letI := cl
  ∃ lg : LieGroup 𝓘(ℝ, EK) ∞ (D.preimage K), letI := lg
  ∃ (rot : I → ℝ → D.preimage K) (h₀ : ∀ i, rot i 0 = 1)
    (hη : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, EK)) inferInstance η),
    (∀ i, Continuous (rot i)) ∧
    (∀ i t, D.proj (rot i t) = r i t) ∧
    (∀ i, ∃ x : D.preimage (B ⊓ K),
      Subgroup.inclusion (Subgroup.comap_mono inf_le_right) x = rot i Real.pi ∧
      ¬ Module.End.HasEigenvalue (σ x) (-1)) ∧
    HasRepresentationLevelAtMost inferInstance η hη
      (fun i ↦ rootCompactGenerator (I := 𝓘(ℝ, EK)) (rot i) (h₀ i)) (1 / 2)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
/-- The compact witness of the chosen nonsplit factor gives the genuine
pseudospherical series on its prescribed connected simple double cover.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem originalLeviFullCompactData_transport
    {EG EK EQ ET FQ FE G E Q A V : Type*}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [CompleteSpace EK] [FiniteDimensional ℝ EK]
    [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [CompleteSpace EQ] [FiniteDimensional ℝ EQ]
    [NormedAddCommGroup ET] [NormedSpace ℝ ET] [CompleteSpace ET] [FiniteDimensional ℝ ET]
    [NormedAddCommGroup FQ] [NormedSpace ℝ FQ] [CompleteSpace FQ] [FiniteDimensional ℝ FQ]
    [NormedAddCommGroup FE] [NormedSpace ℝ FE] [CompleteSpace FE] [FiniteDimensional ℝ FE]
    [AddCommGroup A] [Module ℝ A]
    [Group G] [TopologicalSpace G] [T2Space G]
    [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [Group E] [TopologicalSpace E] [ChartedSpace FE E] [LieGroup 𝓘(ℝ, FE) ∞ E]
    [Group Q] [TopologicalSpace Q] [ChartedSpace FQ Q] [LieGroup 𝓘(ℝ, FQ) ∞ Q]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    (D : AlgebraicDoubleCover G E) (hD : IsCoveringMap (D.proj : E → G))
    (C : AlgebraicDoubleCover G Q)
    (e : Q ≃ₜ* E) (he : ∀ x, D.proj (e x) = C.proj x) (hz : e C.z = D.z)
    (B : Subgroup G) (θ : MulAut G)
    (hs : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EG) ∞ θ)
    (hsi : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EG) ∞ θ.symm)
    [ChartedSpace ET (borelThetaIntersection θ B)]
    [LieGroup 𝓘(ℝ, ET) ∞ (borelThetaIntersection θ B)]
    [chartD : ChartedSpace EK (D.preimage (cartanFixedSubgroup θ))]
    [lieD : LieGroup 𝓘(ℝ, EK) ∞ (D.preimage (cartanFixedSubgroup θ))]
    [CompactSpace (D.preimage (cartanFixedSubgroup θ))]
    [IsKilling ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)]
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (GroupLieAlgebra 𝓘(ℝ, EG) G)]
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG) G)
    (rot : a.root → ℝ → D.preimage (cartanFixedSubgroup θ))
    (hR : IsNormalizedRootFamily (IG := 𝓘(ℝ, EG)) (IK := 𝓘(ℝ, EK)) (IA := 𝓘(ℝ, ET))
      D B (cartanFixedSubgroup θ) (B ⊓ cartanFixedSubgroup θ) θ hs hsi a φ rot)
    [DiscreteTopology ↥(D.preimage (B ⊓ cartanFixedSubgroup θ))]
    (mQ : B.comap C.proj →* ↥((B ⊓ cartanFixedSubgroup θ).comap C.proj))
    (mE : D.preimage B →* D.preimage (B ⊓ cartanFixedSubgroup θ))
    [ConnectedSpace mQ.ker] (hmE : Continuous mE)
    (hQ : mQ.comp (Subgroup.inclusion (Subgroup.comap_mono inf_le_left)) =
      MonoidHom.id ↥((B ⊓ cartanFixedSubgroup θ).comap C.proj))
    (hE : mE.comp (Subgroup.inclusion (Subgroup.comap_mono inf_le_left)) =
      MonoidHom.id ↥(D.preimage (B ⊓ cartanFixedSubgroup θ)))
    (ℓ : B →* Multiplicative A) (roots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ)
    (τ : Representation ℂ ↥((B ⊓ cartanFixedSubgroup θ).comap C.proj) V)
    [Representation.IsIrreducible τ]
    (μ : Representation ℂ ((cartanFixedSubgroup θ).comap C.proj) V)
    (hres : μ.comp (Subgroup.inclusion (Subgroup.comap_mono inf_le_right)) = τ)
    (hdata : OriginalLeviFullCompactData (EK := EQ) C B (cartanFixedSubgroup θ)
      (fun α t ↦ D.proj (rot α t)) τ μ) :
    letI : ChartedSpace EK ↥((cartanFixedSubgroup θ).comap D.proj) := chartD
    letI : LieGroup 𝓘(ℝ, EK) ∞ ↥((cartanFixedSubgroup θ).comap D.proj) := lieD
    let M := B ⊓ cartanFixedSubgroup θ
    let eK : (cartanFixedSubgroup θ).comap C.proj ≃ₜ* D.preimage (cartanFixedSubgroup θ) :=
      coveringPreimageContinuousMulEquiv C.proj D.proj e he (cartanFixedSubgroup θ)
    let eM := coveringPreimageContinuousMulEquiv C.proj D.proj e he M
    let τE := τ.comp eM.symm.toMonoidHom
    let μE : Representation ℂ (D.preimage (cartanFixedSubgroup θ)) V :=
      μ.comp eK.symm.toMonoidHom
    let ℓQ := ℓ.comp (C.proj.subgroupComap B)
    let ℓE := ℓ.comp (D.proj.subgroupComap B)
    let P := normalizedPrincipalSeries 𝓘(ℝ, FQ) (B.comap C.proj)
      ((cartanFixedSubgroup θ).comap C.proj) mQ ℓQ τ roots ν
    let R := normalizedPrincipalSeries 𝓘(ℝ, FE) (D.preimage B)
      (D.preimage (cartanFixedSubgroup θ)) mE ℓE τE roots ν
    letI : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
    letI : AddCommGroup R.toSubmodule := Submodule.addCommGroup (R := ℂ) R.toSubmodule
    IsPseudosphericalMType hR τE ∧ (preimageCover D M).IsGenuine τE ∧
    ∃ hμE : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, EK)) inferInstance μE,
      (preimageCover D (cartanFixedSubgroup θ)).IsGenuine μE ∧ Representation.IsIrreducible μE ∧
      μE.comp (Subgroup.inclusion (Subgroup.comap_mono inf_le_right)) = τE ∧
      HasRepresentationLevelAtMost inferInstance μE hμE (compactRootVectors hR) (1 / 2) ∧
      (IsUnitarizableDistinguishedConstituent P.toRepresentation
        (normalizedPrincipalSeriesLieAction 𝓘(ℝ, FQ) (B.comap C.proj)
          ((cartanFixedSubgroup θ).comap C.proj) mQ ℓQ τ roots ν) μ ↔
       IsUnitarizableDistinguishedConstituent R.toRepresentation
        (normalizedPrincipalSeriesLieAction 𝓘(ℝ, FE) (D.preimage B)
          (D.preimage (cartanFixedSubgroup θ)) mE ℓE τE roots ν) μE) := by
  intro M eK eM τE μE ℓQ ℓE P R
  let K := cartanFixedSubgroup θ
  let : ChartedSpace EK ↥(K.comap D.proj) := chartD
  let : LieGroup 𝓘(ℝ, EK) ∞ ↥(K.comap D.proj) := lieD
  let : CompactSpace (D.preimage K) :=
    inferInstanceAs (CompactSpace (D.preimage (cartanFixedSubgroup θ)))
  let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
  let : AddCommGroup R.toSubmodule := Submodule.addCommGroup (R := ℂ) R.toSubmodule
  obtain ⟨hτz, cK, lK, γ, hγ₀, hμ, hγc, hproj, hEnd, hlevel⟩ := hdata
  let : ChartedSpace EQ ↥(K.comap C.proj) := cK
  let : LieGroup 𝓘(ℝ, EQ) ∞ ↥(K.comap C.proj) := lK
  have hrot (α : a.root) : (fun t ↦ eK (γ α t)) = rot α := by
    have hc : Continuous (fun t ↦ e (γ α t : Q)) :=
      e.continuous.comp (continuous_subtype_val.comp (hγc α))
    have hc' : Continuous (fun t ↦ (rot α t : E)) :=
      continuous_subtype_val.comp (hR.2.2.2.2.2 α).2.1.1.continuous
    have hcomp : (D.proj : E → G) ∘ (fun t ↦ e (γ α t : Q)) =
        (D.proj : E → G) ∘ (fun t ↦ (rot α t : E)) := by
      funext t
      exact (he (γ α t : Q)).trans (hproj α t)
    have hzero : e (γ α 0 : Q) = (rot α 0 : E) := by
      rw [hγ₀ α, (hR.2.2.2.2.2 α).2.1.2.1]
      exact e.map_one
    have heq := hD.eq_of_comp_eq hc hc' hcomp 0 hzero
    exact funext (fun t ↦ Subtype.ext (congrFun heq t))
  have hspec (α : a.root) : ¬ Module.End.HasEigenvalue (τE (prescribedRootElements hR α)) (-1) := by
    obtain ⟨x, hx, hno⟩ := hEnd α
    have hequiv : eM x = prescribedRootElements hR α := by
      apply Subtype.ext
      exact (congrArg (fun y : C.preimage K ↦ e (y : Q)) hx).trans
        (congrArg Subtype.val (congrFun (hrot α) Real.pi))
    change ¬ Module.End.HasEigenvalue (τ (eM.symm (prescribedRootElements hR α))) (-1)
    rw [← hequiv, eM.symm_apply_apply]
    exact hno
  have hsign : τE (preimageCover D M).z = -1 := by
    have heq : eM (preimageCover C M).z = (preimageCover D M).z := Subtype.ext hz
    change τ (eM.symm (preimageCover D M).z) = -1
    rw [← heq, eM.symm_apply_apply]
    exact hτz
  have hγeq (α : a.root) : (fun t ↦ eK.symm (rot α t)) = γ α :=
    funext fun t ↦ by rw [← congrFun (hrot α) t, eK.symm_apply_apply]
  have hdiff (α : a.root) :
      rootCompactGenerator (I := 𝓘(ℝ, EQ)) (fun t ↦ eK.symm (rot α t))
        ((congrArg eK.symm (hR.2.2.2.2.2 α).2.1.2.1).trans eK.symm.map_one) =
      rootCompactGenerator (I := 𝓘(ℝ, EQ)) (γ α) (hγ₀ α) := by
    have hcongr (u v : ℝ → C.preimage K) (hu : u 0 = 1) (hv : v 0 = 1) (h : u = v) :
        rootCompactGenerator (I := 𝓘(ℝ, EQ)) u hu =
        rootCompactGenerator (I := 𝓘(ℝ, EQ)) v hv := by
      subst v
      rfl
    exact hcongr _ _ _ _ (hγeq α)
  have hlevel' : HasRepresentationLevelAtMost inferInstance μ hμ
      (fun α ↦ rootCompactGenerator (I := 𝓘(ℝ, EQ)) (fun t ↦ eK.symm (rot α t))
        ((congrArg eK.symm (hR.2.2.2.2.2 α).2.1.2.1).trans eK.symm.map_one)) (1 / 2) := by
    simpa only [hdiff] using hlevel
  exact genuineLeviFactor_transportedCompact_and_unitarity_iff
    D C.proj e he B θ hs hsi a φ rot hR mQ mE hmE hQ hE ℓ roots ν τ μ hμ hres hspec hsign
    hlevel'

private theorem false_of_connected_group_of_cover_section
    {H Q : Type*} [Group H] [Group Q] [TopologicalSpace H] [ConnectedSpace H]
    [TopologicalSpace Q] [IsTopologicalGroup Q] [ConnectedSpace Q]
    (D : AlgebraicDoubleCover H Q) (hD : IsLocalHomeomorph (D.proj : Q → H))
    (s : H →* Q) (hs : Continuous s) (hsproj : D.proj.comp s = MonoidHom.id H) : False := by
  obtain ⟨e, he, _⟩ := exists_topologicalMulEquiv_connectedComponent_of_cover_section
    D.proj hD s hs hsproj
  have hz : D.z ∈ Subgroup.connectedComponentOfOne Q := by
    change D.z ∈ connectedComponent (1 : Q)
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact Set.mem_univ _
  obtain ⟨x, hx⟩ := e.surjective ⟨D.z, hz⟩
  have hsz : s x = D.z := (DFunLike.congr_fun he x).symm.trans (congrArg Subtype.val hx)
  have hx₁ : x = 1 := (DFunLike.congr_fun hsproj x).symm.trans ((congrArg D.proj hsz).trans D.proj_z)
  exact D.z_ne_one (hsz.symm.trans (hx₁ ▸ s.map_one))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3600000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- An irreducible constituent of the original ambient Cartan restriction
to a full factor pullback has a compact extension. For every selected
Cartan constituent on the identity component, its compact extension of
level at most one half gives the same unitarizability test at the same
normalized parameter. The full compact type is chosen independently
of the coefficient on the identity component.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem originalLeviFactor_exists_compactType_and_unitarizable_iff
    {G X H F FQ EB EK FQₖ Eₖ A A₀ U W I J : Type*}
    [Group G] [Group X] [Group H] [TopologicalSpace X] [TopologicalSpace H]
    [IsTopologicalGroup X] [IsTopologicalGroup H] [T2Space X] [T2Space H] [ConnectedSpace H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup FQ] [NormedSpace ℝ FQ] [CompleteSpace FQ] [FiniteDimensional ℝ FQ]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [NormedAddCommGroup FQₖ] [NormedSpace ℝ FQₖ] [FiniteDimensional ℝ FQₖ]
    [NormedAddCommGroup Eₖ] [NormedSpace ℝ Eₖ] [FiniteDimensional ℝ Eₖ]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [AddCommGroup A₀] [Module ℝ A₀]
    [AddCommGroup U] [Module ℂ U] [Module ℝ U] [IsScalarTower ℝ ℂ U] [Module.Finite ℂ U]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
    [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W]
    (C : AlgebraicDoubleCover G X) (f : H →* G) [Finite f.ker]
    (B K : Subgroup G) [ChartedSpace Eₖ (C.preimage K)] [LieGroup 𝓘(ℝ, Eₖ) ∞ (C.preimage K)]
    (κ : Representation ℂ (C.preimage K) U)
    (hκ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, Eₖ)) inferInstance κ)
    (ξ : J → ℝ → C.preimage K) (hsξ : ∀ j, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Eₖ) ∞ (ξ j))
    (hξ₀ : ∀ j, ξ j 0 = 1) (hξneg : ∀ j t, ξ j (-t) = (ξ j t)⁻¹)
    (hκlevel : HasRepresentationLevelAtMost inferInstance κ hκ
      (fun j ↦ rootCompactGenerator (I := 𝓘(ℝ, Eₖ)) (ξ j) (hξ₀ j)) (1 / 2))
    (hκend : ∀ j, ¬ Module.End.HasEigenvalue (κ (ξ j Real.pi)) (-1))
    (hlift : ∀ x : C.preimage (B ⊓ K), ∃ a : H ≃ₜ* H, ∀ y,
      f (a y) = C.proj (x : X) * f y * (C.proj (x : X))⁻¹)
    (ℓ₀ : B →* Multiplicative A₀) (d : A →ₗ[ℝ] A₀) (hd : Function.Injective d)
    (roots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ) :
    let P := doubleCoverPullbackSubgroup C f
    let D := doubleCoverPullback C f
    let R := Subgroup.connectedComponentOfOne P
    let pR := D.proj.comp R.subtype
    let qF := f.comp D.proj
    let qR := f.comp pR
    let B_H := B.comap f
    let K_H := K.comap f
    let BF := D.preimage B_H
    let KF := D.preimage K_H
    let MF := D.preimage (B_H ⊓ K_H)
    let BR := B_H.comap pR
    let KR := K_H.comap pR
    let MR := (B_H ⊓ K_H).comap pR
    let i₀ : C.preimage (B ⊓ K) →* C.preimage K := Subgroup.inclusion (Subgroup.comap_mono inf_le_right)
    let iF : MF →* KF := Subgroup.inclusion (Subgroup.comap_mono inf_le_right)
    let iR : MR →* KR := Subgroup.inclusion (Subgroup.comap_mono inf_le_right)
    let jF : MF →* C.preimage (B ⊓ K) := doubleCoverPullbackPreimageToAmbient C f (B ⊓ K)
    let jR : MR →* C.preimage (B ⊓ K) := jF.comp (R.subtype.subgroupComap MF)
    let kF : KF →* C.preimage K := doubleCoverPullbackPreimageToAmbient C f K
    let kR : KR →* C.preimage K := kF.comp (R.subtype.subgroupComap KF)
    let ρ := κ.comp i₀
    IsIrreducible ρ → ρ (preimageCover C (B ⊓ K)).z = -1 →
    IsLocalHomeomorph (D.proj : P → H) →
    (ConnectedSpace P ∨ ∃ s : H →* P, Continuous s ∧ D.proj.comp s = MonoidHom.id H) →
    (∀ x : ↥(B_H ⊓ K_H), x ^ 2 = 1) →
    ∀ [ChartedSpace F P] [LieGroup 𝓘(ℝ, F) ∞ P]
      [ChartedSpace FQ R] [LieGroup 𝓘(ℝ, FQ) ∞ R]
      [ChartedSpace EB BF] [LieGroup 𝓘(ℝ, EB) ∞ BF]
      [ChartedSpace EK KF] [LieGroup 𝓘(ℝ, EK) ∞ KF] [CompactSpace KF] [Finite MF]
      [ChartedSpace FQₖ KR] [LieGroup 𝓘(ℝ, FQₖ) ∞ KR],
    ∀ (b : P → BF) (k : P → KF),
      (∀ x, (b x : P) * (k x : P) = x) →
      ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, EB) ∞ b → ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, EK) ∞ k →
    ∀ (mF : BF →* MF) (mR : BR →* MR)
      [connF : ConnectedSpace mF.ker] [connR : ConnectedSpace mR.ker],
      Continuous mF → Continuous mR →
      mF.comp (Subgroup.inclusion (Subgroup.comap_mono inf_le_left)) = MonoidHom.id MF →
      mR.comp (Subgroup.inclusion (Subgroup.comap_mono inf_le_left)) = MonoidHom.id MR →
    ∀ (ℓF : BF →* Multiplicative A) (ℓR : BR →* Multiplicative A),
      ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun x ↦ (ℓF x).toAdd) →
      (∀ x : BR, ℓF (R.subtype.subgroupComap BF x) = ℓR x) →
      (∀ x : BF, d (ℓF x).toAdd = (ℓ₀ (qF.subgroupComap B x)).toAdd) →
      (∀ x : BR, d (ℓR x).toAdd = (ℓ₀ (qR.subgroupComap B x)).toAdd) →
    ∀ (γ : I → ℝ → KR) (_hsγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, FQₖ) ∞ (γ i))
      (hγ₀ : ∀ i, γ i 0 = 1),
      (∀ i s t, γ i (s + t) = γ i s * γ i t) → (∀ i, γ i (4 * Real.pi) = 1) →
      (Subgroup.closure (Set.range fun x : I × ℝ ↦ γ x.1 x.2) = ⊤) →
    ∀ (endR : I → MR), (∀ i, iR (endR i) = γ i Real.pi) →
      (Function.Injective pR → Subgroup.closure (Set.range endR) = ⊤) →
      (∀ i, ∃ j : J, (∀ t, kR (γ i t) = ξ j t) ∨ (∀ t, kR (γ i t) = ξ j (-t))) →
      (∀ (x : C.preimage (B ⊓ K)) i,
        (∀ t, (C.proj (x : X))⁻¹ * qR (γ i t) * C.proj (x : X) = qR (γ i t)) ∨
          (∀ t, (C.proj (x : X))⁻¹ * qR (γ i t) * C.proj (x : X) = qR (γ i (-t)))) →
    ∀ (σ : Representation ℂ MF W) [IsIrreducible σ],
      (∃ e : IntertwiningMap σ (ρ.comp jF), Function.Injective e) →
    ∃ η : Representation ℂ KF W, η.comp iF = σ ∧
    (ConnectedSpace P → OriginalLeviFullCompactData (EK := EK) D B_H K_H
      (fun i t ↦ pR (γ i t)) σ η) ∧
    ((∃ s : H →* P, Continuous s ∧ D.proj.comp s = MonoidHom.id H) →
      ∀ [ChartedSpace F H] [LieGroup 𝓘(ℝ, F) ∞ H] [DiscreteTopology ↥(B_H ⊓ K_H)]
        (mH : B_H →* ↥(B_H ⊓ K_H)), Continuous mH →
        (∀ x, mH (Subgroup.inclusion inf_le_left x) = x) →
        ∀ logH : B_H →* Multiplicative A,
        (∀ x : BF, ℓF x = logH (D.proj.subgroupComap B_H x)) →
        let FF := normalizedPrincipalSeries 𝓘(ℝ, F) BF KF mF ℓF σ roots ν
        letI : AddCommGroup FF.toSubmodule := Submodule.addCommGroup (R := ℂ) FF.toSubmodule
        (IsUnitarizableDistinguishedConstituent (L := GroupLieAlgebra 𝓘(ℝ, F) P) FF.toRepresentation
          (normalizedPrincipalSeriesLieAction 𝓘(ℝ, F) BF KF mF ℓF σ roots ν) η ↔
          SphericalPrincipalSeriesUnitarizable (F := F) B_H K_H mH logH roots ν)) ∧
    ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
      [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
      (τ : Representation ℂ MR V) [IsIrreducible τ]
      (μ : Representation ℂ KR V) (hμ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, FQₖ)) inferInstance μ),
      μ.comp iR = τ →
      HasRepresentationLevelAtMost inferInstance μ hμ
        (fun i ↦ rootCompactGenerator (I := 𝓘(ℝ, FQₖ)) (γ i) (hγ₀ i)) (1 / 2) →
      (∃ e : IntertwiningMap τ (ρ.comp jR), Function.Injective e) →
    let FR := normalizedPrincipalSeries 𝓘(ℝ, FQ) BR KR mR ℓR τ roots ν
    let FF := normalizedPrincipalSeries 𝓘(ℝ, F) BF KF mF ℓF σ roots ν
    let : AddCommGroup FR.toSubmodule := Submodule.addCommGroup (R := ℂ) FR.toSubmodule
    let : AddCommGroup FF.toSubmodule := Submodule.addCommGroup (R := ℂ) FF.toSubmodule
    IsUnitarizableDistinguishedConstituent (L := GroupLieAlgebra 𝓘(ℝ, FQ) R) FR.toRepresentation
      (normalizedPrincipalSeriesLieAction 𝓘(ℝ, FQ) BR KR mR ℓR τ roots ν) μ ↔
    IsUnitarizableDistinguishedConstituent (L := GroupLieAlgebra 𝓘(ℝ, F) P) FF.toRepresentation
      (normalizedPrincipalSeriesLieAction 𝓘(ℝ, F) BF KF mF ℓF σ roots ν) η := by
  classical
  intro P D R pR qF qR B_H K_H BF KF MF BR KR MR i₀ iF iR jF jR kF kR ρ
    hρ hz hD hclass hsq _ _ _ _ _ _ chartKF lieKF _ finiteMF chartKR lieKR b k hbk hb hk
    mF mR connF connR hmF hmR hretF hretR ℓF ℓR hℓF hlogs hlogF hlogR
    γ hsγ hγ₀ hγmul hγper hγgen endR hend hgenEnd hmatch hrot σ _ ⟨vF, hvF⟩
  let : IsIrreducible ρ := hρ
  have hFK (x : MF) : kF (iF x) = i₀ (jF x) := Subtype.ext rfl
  have hRK (x : MR) : kR (iR x) = i₀ (jR x) := Subtype.ext rfl
  let z := (preimageCover D (B_H ⊓ K_H)).z
  have hzσ : σ z = -1 := by
    apply LinearMap.ext
    intro x
    apply hvF
    change vF (σ z x) = vF (-x)
    rw [vF.isIntertwining, map_neg]
    change ρ (jF z) (vF x) = -(vF x)
    rw [show jF z = (preimageCover C (B ⊓ K)).z from Subtype.ext rfl, hz]
    rfl
  rcases hclass with hconn | ⟨s, hs, hsproj⟩
  · let : ConnectedSpace P := hconn
    let w := doubleCoverPullbackToTotal C f
    let wR := w.comp R.subtype
    have hqF : qF = C.proj.comp w := (doubleCoverPullback_commutes C f).symm
    have hqR : qR = C.proj.comp wR := congrArg (fun p : P →* G ↦ p.comp R.subtype) hqF
    let : ChartedSpace EK (K.comap qF) := chartKF
    let : LieGroup 𝓘(ℝ, EK) ∞ (K.comap qF) := lieKF
    let : Finite ↥((B ⊓ K).comap qF) := finiteMF
    let : ChartedSpace FQₖ (K.comap qR) := chartKR
    let : LieGroup 𝓘(ℝ, FQₖ) ∞ (K.comap qR) := lieKR
    obtain ⟨e, he⟩ := exists_topologicalMulEquiv_connectedComponent_of_connected_equiv
      (ContinuousMulEquiv.refl P)
    let c := e.symm
    have hc (x : R) : c x = (x : P) := by
      have h := DFunLike.congr_fun he (c x)
      change (e (e.symm x) : P) = c x at h
      rw [e.apply_symm_apply] at h
      exact h.symm
    have hproj (x : R) : qF (c x) = qR x := congrArg qF (hc x)
    let cK := coveringPreimageContinuousMulEquiv qR qF c hproj K
    let cM := coveringPreimageContinuousMulEquiv qR qF c hproj (B ⊓ K)
    let rot (i : I) (t : ℝ) := cK (γ i t)
    let endF (i : I) := cM (endR i)
    let : CompleteSpace Eₖ := FiniteDimensional.complete ℝ Eₖ
    let : CompleteSpace EK := FiniteDimensional.complete ℝ EK
    let : CompleteSpace FQₖ := FiniteDimensional.complete ℝ FQₖ
    have hcK : ContMDiff 𝓘(ℝ, FQₖ) 𝓘(ℝ, EK) ∞ cK :=
      TauCeti.Lie.contMDiff_of_continuous_monoidHom cK.toMonoidHom cK.continuous
    have hsrot (i : I) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EK) ∞ (rot i) := hcK.comp (hsγ i)
    have hrot₀ (i : I) : rot i 0 = 1 := (congrArg cK (hγ₀ i)).trans cK.map_one
    have hmul (i : I) (t z : ℝ) : rot i (t + z) = rot i t * rot i z := by
      exact (congrArg cK (hγmul i t z)).trans (cK.map_mul _ _)
    have hper (i : I) : rot i (4 * Real.pi) = 1 := (congrArg cK (hγper i)).trans cK.map_one
    have hgen : Subgroup.closure (Set.range fun x : I × ℝ ↦ rot x.1 x.2) = ⊤ := by
      change Subgroup.closure (Set.range (cK.toMonoidHom ∘ fun x : I × ℝ ↦ γ x.1 x.2)) = ⊤
      rw [Set.range_comp, ← MonoidHom.map_closure, hγgen,
        Subgroup.map_top_of_surjective _ cK.surjective]
    have hendF (i : I) : iF (endF i) = rot i Real.pi :=
      Subtype.ext (congrArg (fun x : KR ↦ c (x : R)) (hend i))
    have hrotproj (i : I) (t : ℝ) : qF (rot i t) = qR (γ i t) := hproj (γ i t : R)
    have hrotF (x : C.preimage (B ⊓ K)) (i : I) :
        (∀ t, (C.proj (x : X))⁻¹ * qF (rot i t) * C.proj (x : X) = qF (rot i t)) ∨
          (∀ t, (C.proj (x : X))⁻¹ * qF (rot i t) * C.proj (x : X) = qF (rot i (-t))) := by
      simpa only [hrotproj] using hrot x i
    have hcont : Continuous kF := by
      apply continuous_induced_rng.mpr
      change Continuous (fun x : KF ↦ ((x : P) : H × X).2)
      exact continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
    have hkF : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, Eₖ) ∞ kF :=
      TauCeti.Lie.contMDiff_of_continuous_monoidHom kF hcont
    let β : Representation ℂ KF U := κ.comp kF
    let hβ := hκ.comp kF hkF
    have hrotK (i : I) (t : ℝ) : kF (rot i t) = kR (γ i t) :=
      Subtype.ext (congrArg w (hc (γ i t : R)))
    choose j hj using hmatch
    have hβlevel := hasRepresentationLevelAtMost_comp_of_restricted_or_reversed_rotations
      inferInstance κ hκ kF hkF j ξ rot hsξ hsrot hξ₀ hrot₀
      (fun i ↦ by simpa only [hrotK] using hj i) (1 / 2) hκlevel
    have hβM : β.comp iF = ρ.comp jF := by
      apply MonoidHom.ext
      intro x
      exact congrArg (fun k : C.preimage K ↦ κ k) (hFK x)
    let vF' : IntertwiningMap σ (β.comp iF) :=
      ⟨vF.toLinearMap, fun x ↦ by rw [hβM]; exact vF.isIntertwining' x⟩
    have hvF' : Function.Injective vF' := hvF
    obtain ⟨η, hη, hηres, hηlevel, _⟩ := exists_compactExtension_of_cartanEmbedding
      iF β hβ rot hsrot hrot₀ hmul hper hgen hβlevel endF hendF σ vF' hvF'
    refine ⟨η, hηres, ?_, ?_, ?_⟩
    · intro _
      refine ⟨hzσ, chartKF, lieKF, rot, hrot₀, hη, (fun i ↦ (hsrot i).continuous), ?_, ?_, hηlevel⟩
      · intro i t
        exact congrArg D.proj (hc (γ i t : R))
      · intro i
        refine ⟨endF i, hendF i, ?_⟩
        have hambient : ¬ Module.End.HasEigenvalue (ρ (jF (endF i))) (-1) := by
          change ¬ Module.End.HasEigenvalue (κ (i₀ (jF (endF i)))) (-1)
          rw [← hFK, hendF, hrotK]
          rcases hj i with h | h
          · rw [h]
            exact hκend (j i)
          · rw [h, hξneg, hasEigenvalue_inv_neg_one_iff]
            exact hκend (j i)
        intro heig
        obtain ⟨v, hv, hv₀⟩ := heig.exists_hasEigenvector
        apply hambient
        refine Module.End.hasEigenvalue_of_hasEigenvector
          ⟨Module.End.mem_eigenspace_iff.mpr ?_, fun h ↦ hv₀ (hvF (h.trans vF.map_zero.symm))⟩
        let x : MF := endF i
        have hvσ : σ x v = (-1 : ℂ) • v := Module.End.mem_eigenspace_iff.mp hv
        exact (IntertwiningMap.isIntertwining σ (ρ.comp jF) vF x v).symm.trans
          ((congrArg vF hvσ).trans (vF.map_smul _ _))
    · rintro ⟨s, hs, hsproj⟩
      exact (false_of_connected_group_of_cover_section D hD s hs hsproj).elim
    intro V _ _ _ _ _ τ _ μ hμ hres hμlevel hτ
    have hγeq (i : I) : (fun t ↦ cK.symm (rot i t)) = γ i := funext (fun t ↦ cK.symm_apply_apply (γ i t))
    have hZ (i : I) : rootCompactGenerator (I := 𝓘(ℝ, FQₖ)) (fun t ↦ cK.symm (rot i t))
        ((congrArg cK.symm (hrot₀ i)).trans cK.symm.map_one) =
        rootCompactGenerator (I := 𝓘(ℝ, FQₖ)) (γ i) (hγ₀ i) := by
      have hcongr (u v : ℝ → KR) (hu : u 0 = 1) (hv : v 0 = 1) (h : u = v) :
          rootCompactGenerator (I := 𝓘(ℝ, FQₖ)) u hu = rootCompactGenerator (I := 𝓘(ℝ, FQₖ)) v hv := by
        subst v
        rfl
      exact hcongr _ _ _ _ (hγeq i)
    have hμlevel' := hμlevel
    rw [← funext hZ] at hμlevel'
    let mF' : B.comap qF →* ↥((B ⊓ K).comap qF) := mF
    let mR' : B.comap qR →* ↥((B ⊓ K).comap qR) := mR
    let : ConnectedSpace mF'.ker := connF
    let : ConnectedSpace mR'.ker := connR
    exact doubleCoverPullback_coordinate_unitarizable_iff_of_cartan_constituents
      (F := F) (Fₖ := EK) (FQ := FQ) (FQₖ := FQₖ)
      C f wR c (fun x ↦ congrArg w (hc x)) qF hqF qR hqR B K hlift mF' hmF hretF ℓF ℓ₀ d hd hlogF
      ρ σ η hη rot hsrot hrot₀ hmul hper hgen hηlevel hrotF endF roots ν mR' hretR ℓR hlogR
      τ μ hμ hμlevel' hendF hres hηres hτ ⟨vF, hvF⟩
  · obtain ⟨e, _, he⟩ := exists_topologicalMulEquiv_connectedComponent_of_cover_section
      D.proj hD s hs hsproj
    have hpRi : Function.Injective pR := by
      intro x y h
      obtain ⟨u, rfl⟩ := e.surjective x
      obtain ⟨v, rfl⟩ := e.surjective y
      exact congrArg e ((DFunLike.congr_fun he u).symm.trans (h.trans (DFunLike.congr_fun he v)))
    have hsqR (i : I) : endR i ^ 2 = 1 := by
      apply Subtype.ext
      apply hpRi
      exact congrArg (fun z : ↥(B_H ⊓ K_H) ↦ (z : H)) (hsq (pR.subgroupComap (B_H ⊓ K_H) (endR i)))
    have hps (i : I) : ¬ Module.End.HasEigenvalue ((ρ.comp jR) (endR i)) (-1) := by
      change ¬ Module.End.HasEigenvalue (κ (i₀ (jR (endR i)))) (-1)
      rw [← hRK, hend]
      obtain ⟨j, h | h⟩ := hmatch i
      · rw [h]; exact hκend j
      · rw [h, hξneg, hasEigenvalue_inv_neg_one_iff]; exact hκend j
    have htriv := representation_eq_one_of_generated_by_involutions (ρ.comp jR) endR (hgenEnd hpRi) hsqR hps
    have hσtriv (x : MF) (hx : (x : P) ∈ R) : σ x = 1 := by
      let y : MR := ⟨⟨x, hx⟩, x.property⟩
      have hj : jF x = jR y := Subtype.ext rfl
      apply LinearMap.ext
      intro w
      apply hvF
      change vF (σ x w) = vF w
      rw [vF.isIntertwining]
      change ρ (jF x) (vF w) = vF w
      rw [hj, show ρ (jR y) = 1 from htriv y]
      rfl
    obtain ⟨η, _, ⟨eσ⟩, hbase, hunit⟩ :=
      splitLeviFactor_coordinate_selectedCompact_and_unitarity_iff
        (F := F) (FQ := FQ) (FQₖ := FQₖ) (J := I) (U := ↥(C.preimage (B ⊓ K))) (W₀ := U)
        D hD s hs hsproj B_H K_H hsq
        pR (ContinuousMulEquiv.refl R) (fun _ ↦ rfl) roots ν
        mF hmF (DFunLike.congr_fun hretF) mR hmR hretR mR hretR ℓF ℓR hℓF hlogs
        b k hbk hb hk σ hzσ hσtriv
    let l := eσ.toLinearEquiv
    let η' : Representation ℂ KF W := l.conjRingEquiv.toMonoidHom.comp η
    have hη' (x : KF) (z : ℂ) : η' x (l z) = l (η x z) := by
      change l (η x (l.symm (l z))) = l (η x z)
      rw [l.symm_apply_apply]
    have hηres : η'.comp iF = σ := by
      apply MonoidHom.ext
      intro x
      apply LinearMap.ext
      intro z
      obtain ⟨y, rfl⟩ := l.surjective z
      exact (hη' (iF x) y).trans (DFunLike.congr_fun (eσ.toIntertwiningMap.isIntertwining' x) y)
    let eη : Representation.Equiv η η' :=
      .mk l (fun x ↦ LinearMap.ext (fun z ↦ (hη' x z).symm))
    refine ⟨η', hηres, ?_, ?_, ?_⟩
    · intro hconn
      let := hconn
      exact (false_of_connected_group_of_cover_section D hD s hs hsproj).elim
    · intro _ _ _ _ mH hmH hH logH hlog
      have hbase' := hbase mH hmH hH logH
        (fun x ↦ hlog (R.subtype.subgroupComap BF x))
      have hηunit := normalizedPrincipalSeries_distinguished_unitarizable_iff_of_type_equivs
        (E := F) BF KF MF mF ℓF σ σ η η' (Representation.Equiv.refl σ) eη roots ν
      exact hηunit.symm.trans hbase'
    intro V _ _ _ _ _ τ _ μ hμ hres hμlevel ⟨vR, hvR⟩
    obtain ⟨_, _, _, _, hcompare⟩ :=
      hunit τ jR ρ htriv vR hvR γ hsγ hγ₀ hγmul hγper hγgen endR hend
    exact (hcompare μ hμ hres hμlevel).trans
      (normalizedPrincipalSeries_distinguished_unitarizable_iff_of_type_equivs
        (E := F) BF KF MF mF ℓF σ σ η η' (Representation.Equiv.refl σ) eη roots ν)

end Langlands.RealCoveringGroups
