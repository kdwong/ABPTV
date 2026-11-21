import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviEquation82b
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviFactorConstituentUnitarity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviLinearFactorComparison

/-! # Equation (8.4) at the restricted simple-factor parameters -/

noncomputable section

open LieAlgebra LieModule RealCoveringGroup Representation
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] tangentFiniteDimensional

local instance : ENat.LEInfty (minSmoothness ℝ 3) :=
  ⟨by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩

/-- Unitarizability of the distinguished constituent of the given
normalized principal series at the specified parameter.

Blueprint: unitary_shimura.distinguished_constituent_actions
-/
abbrev normalizedPrincipalSeriesUnitarizable
    {G F A M V W : Type*} [Group G] [Group M] [TopologicalSpace G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    [ChartedSpace F G] [LieGroup 𝓘(ℝ, F) ∞ G]
    [AddCommGroup A] [Module ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V] [AddCommGroup W] [Module ℂ W]
    (B K : Subgroup G) (m : B →* M) (ℓ : B →* Multiplicative A)
    (δ : Representation ℂ M V) (roots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ)
    (μ : Representation ℂ K W) : Prop :=
  let P := normalizedPrincipalSeries 𝓘(ℝ, F) B K m ℓ δ roots ν
  letI : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
  IsUnitarizableDistinguishedConstituent (L := GroupLieAlgebra 𝓘(ℝ, F) G) P.toRepresentation
    (normalizedPrincipalSeriesLieAction 𝓘(ℝ, F) B K m ℓ δ roots ν) μ

/-- The real-parameter correspondence on the prescribed connected
simple double cover, in its normalized Borel coordinates. The endpoint
and differential conditions are those of its normalized compact
rotations.

Blueprint: unitary_shimura.complex_parameter_reduction
-/
abbrev RealGenuineSphericalComparison
    {G E FE EK A A' I : Type*} [Group G] [Group E] [TopologicalSpace E]
    [NormedAddCommGroup FE] [NormedSpace ℝ FE] [CompleteSpace FE] [FiniteDimensional ℝ FE]
    [ChartedSpace FE E] [LieGroup 𝓘(ℝ, FE) ∞ E]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK]
    [AddCommGroup A] [Module ℝ A] [AddCommGroup A'] [Module ℝ A']
    (D : AlgebraicDoubleCover G E) (B K : Subgroup G)
    [ChartedSpace EK (D.preimage K)]
    (e : I → D.preimage (B ⊓ K))
    (v : I → GroupLieAlgebra 𝓘(ℝ, EK) (D.preimage K))
    (m : D.preimage B →* D.preimage (B ⊓ K)) (ℓ : B →* Multiplicative A)
    (roots : Finset (A →ₗ[ℝ] ℝ)) (D₀ : A' →ₗ[ℝ] A) (S : Set (A' →ₗ[ℝ] ℂ)) : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
      [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
      (δ : Representation ℂ (D.preimage (B ⊓ K)) V)
      (κ : Representation ℂ (D.preimage K) V)
      (hκ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, EK)) inferInstance κ),
      Representation.IsIrreducible δ →
      (∀ i, ¬ Module.End.HasEigenvalue (δ (e i)) (-1)) →
      (preimageCover D K).IsGenuine κ → Representation.IsIrreducible κ →
      κ.comp (Subgroup.inclusion (Subgroup.comap_mono inf_le_right)) = δ →
      HasRepresentationLevelAtMost inferInstance κ hκ v (1 / 2) →
      ∀ ν : A →ₗ[ℝ] ℂ, (∀ x, (ν x).im = 0) →
        (normalizedPrincipalSeriesUnitarizable (F := FE) (D.preimage B) (D.preimage K) m
          (ℓ.comp (D.proj.subgroupComap B)) δ roots ν κ ↔ ν.comp D₀ ∈ S)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3700000 in
/-- Apply the real-parameter correspondence on the prescribed simple
double cover to the original normalized constituent of a nonsplit
factor of the Levi. The compact type and its restriction are the
transport of the types selected in the Levi product.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem originalLeviNonsplitFactor_iff_of_realCorrespondence
    {EG EK EQ ET FQ FE G E Q A A' : Type*} {V : Type}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [CompleteSpace EK] [FiniteDimensional ℝ EK]
    [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [CompleteSpace EQ] [FiniteDimensional ℝ EQ]
    [NormedAddCommGroup ET] [NormedSpace ℝ ET] [CompleteSpace ET] [FiniteDimensional ℝ ET]
    [NormedAddCommGroup FQ] [NormedSpace ℝ FQ] [CompleteSpace FQ] [FiniteDimensional ℝ FQ]
    [NormedAddCommGroup FE] [NormedSpace ℝ FE] [CompleteSpace FE] [FiniteDimensional ℝ FE]
    [AddCommGroup A] [Module ℝ A] [AddCommGroup A'] [Module ℝ A']
    [Group G] [TopologicalSpace G] [T2Space G]
    [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [Group E] [TopologicalSpace E] [ChartedSpace FE E] [LieGroup 𝓘(ℝ, FE) ∞ E]
    [Group Q] [TopologicalSpace Q] [ChartedSpace FQ Q] [LieGroup 𝓘(ℝ, FQ) ∞ Q]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    (D : AlgebraicDoubleCover G E) (hD : IsCoveringMap (D.proj : E → G))
    (C : AlgebraicDoubleCover G Q)
    (e : Q ≃ₜ* E) (he : ∀ x, D.proj (e x) = C.proj x) (hz : e C.z = D.z)
    (B K : Subgroup G) (θ : MulAut G) (hK : K = cartanFixedSubgroup θ)
    (hs : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EG) ∞ θ)
    (hsi : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EG) ∞ θ.symm)
    [ChartedSpace ET (borelThetaIntersection θ B)]
    [LieGroup 𝓘(ℝ, ET) ∞ (borelThetaIntersection θ B)]
    [ChartedSpace EK (D.preimage K)]
    [LieGroup 𝓘(ℝ, EK) ∞ (D.preimage K)]
    [CompactSpace (D.preimage K)]
    [IsKilling ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)]
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (GroupLieAlgebra 𝓘(ℝ, EG) G)]
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG) G)
    (rot : a.root → ℝ → D.preimage K)
    (hR : IsNormalizedRootFamily (IG := 𝓘(ℝ, EG)) (IK := 𝓘(ℝ, EK)) (IA := 𝓘(ℝ, ET))
      D B K (B ⊓ K) θ hs hsi a φ rot)
    [DiscreteTopology ↥(D.preimage (B ⊓ K))]
    (mQ : B.comap C.proj →* ↥((B ⊓ K).comap C.proj))
    (mE : D.preimage B →* D.preimage (B ⊓ K))
    [connQ : ConnectedSpace mQ.ker] (hmE : Continuous mE)
    (hQ : mQ.comp (Subgroup.inclusion (Subgroup.comap_mono inf_le_left)) =
      MonoidHom.id ↥((B ⊓ K).comap C.proj))
    (hE : mE.comp (Subgroup.inclusion (Subgroup.comap_mono inf_le_left)) =
      MonoidHom.id ↥(D.preimage (B ⊓ K)))
    (ℓ : B →* Multiplicative A) (roots : Finset (A →ₗ[ℝ] ℝ))
    (τ : Representation ℂ ↥((B ⊓ K).comap C.proj) V)
    [Representation.IsIrreducible τ]
    (μ : Representation ℂ (K.comap C.proj) V)
    (hres : μ.comp (Subgroup.inclusion (Subgroup.comap_mono inf_le_right)) = τ)
    (hdata : OriginalLeviFullCompactData (EK := EQ) C B K
      (fun α t ↦ D.proj (rot α t)) τ μ)
    (D₀ : A' →ₗ[ℝ] A) (S : Set (A' →ₗ[ℝ] ℂ)) :
    RealGenuineSphericalComparison (FE := FE) D B K (prescribedRootElements hR)
      (compactRootVectors hR) mE ℓ roots D₀ S →
    ∀ ν : A →ₗ[ℝ] ℂ, (∀ x, (ν x).im = 0) →
      (normalizedPrincipalSeriesUnitarizable (F := FQ) (C.preimage B) (C.preimage K) mQ
        (ℓ.comp (C.proj.subgroupComap B)) τ roots ν μ ↔ ν.comp D₀ ∈ S) := by
  subst K
  intro hreal ν hν
  obtain ⟨hδ, _, hκ, hgen, hirr, hres', hlevel, hcomparison⟩ :=
    originalLeviFullCompactData_transport (EG := EG) (EK := EK) (EQ := EQ)
      (ET := ET) (FQ := FQ) (FE := FE) D hD C e he hz B θ hs hsi a φ rot hR
      mQ mE hmE hQ hE ℓ roots ν τ μ hres hdata
  let eM := coveringPreimageContinuousMulEquiv C.proj D.proj e he (B ⊓ cartanFixedSubgroup θ)
  let eK := coveringPreimageContinuousMulEquiv C.proj D.proj e he (cartanFixedSubgroup θ)
  let τE := τ.comp eM.symm.toMonoidHom
  let μE := μ.comp eK.symm.toMonoidHom
  have hrealE := hreal (V := V) τE μE hκ hδ.1 hδ.2 hgen hirr hres' hlevel ν hν
  constructor
  · intro hu
    exact hrealE.mp (hcomparison.mp hu)
  · intro hu
    exact hcomparison.mpr (hrealE.mpr hu)


section MatchedLevis

open scoped Classical

local notation "Chart" F:arg => 𝓘(ℝ, F)
local notation "Tangent" F:arg H:arg => GroupLieAlgebra (Chart F) H

variable {ι G X : Type} [Fintype ι] [DecidableEq ι]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X]
  (C : AlgebraicDoubleCover G X) (B L : Subgroup G) (θ : MulAut G)
  {H : ι → Type} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
  (u : ∀ i, H i →* L)

set_option quotPrecheck false in
local notation "K" => cartanFixedSubgroup θ
set_option quotPrecheck false in
local notation "L̃" => C.preimage L
set_option quotPrecheck false in
local notation "BL" => B.comap L.subtype
set_option quotPrecheck false in
local notation "KL" => (K).comap L.subtype
set_option quotPrecheck false in
local notation "B̃L" => (preimageCover C L).preimage BL
set_option quotPrecheck false in
local notation "K̃L" => (preimageCover C L).preimage KL
set_option quotPrecheck false in
local notation "f" => (fun i ↦ L.subtype.comp (u i))
local notation "Q[" i "]" => doubleCoverPullbackSubgroup C (f i)
local notation "D[" i "]" => doubleCoverPullback C (f i)
local notation "B[" i "]" => B.comap (f i)
set_option quotPrecheck false in
local notation "K[" i "]" => (K).comap (f i)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4800000 in
/-- Combine the normalized covering Levi formula with the corresponding
linear Levi formula. On each component use the split-cover spherical
test or the real-parameter correspondence on the prescribed connected
double cover. The Cartan equalities identify the centre conditions
and the parameters of the matched simple factors.

Blueprint: unitary_shimura.complex_parameter_reduction
-/
theorem originalLevis_ambientUnitary_iff_of_matched_factors
    {E_L V V' U ι' : Type} {F A EK ET EC Aref Y : ι → Type} {A' : ι' → Type}
    [NormedAddCommGroup E_L] [NormedSpace ℝ E_L] [FiniteDimensional ℝ E_L] [CompleteSpace E_L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup V'] [Module ℝ V']
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedSpace ℝ U]
    [IsScalarTower ℝ ℂ U] [Module.Finite ℂ U]
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    [∀ i, FiniteDimensional ℝ (F i)] [∀ i, CompleteSpace (F i)]
    [∀ i, NormedAddCommGroup (EK i)] [∀ i, NormedSpace ℝ (EK i)]
    [∀ i, FiniteDimensional ℝ (EK i)] [∀ i, CompleteSpace (EK i)]
    [∀ i, NormedAddCommGroup (ET i)] [∀ i, NormedSpace ℝ (ET i)]
    [∀ i, FiniteDimensional ℝ (ET i)] [∀ i, CompleteSpace (ET i)]
    [∀ i, NormedAddCommGroup (EC i)] [∀ i, NormedSpace ℝ (EC i)]
    [∀ i, FiniteDimensional ℝ (EC i)] [∀ i, CompleteSpace (EC i)]
    [∀ i, NormedAddCommGroup (A i)] [∀ i, NormedSpace ℝ (A i)]
    [∀ i, AddCommGroup (A' i)] [∀ i, Module ℝ (A' i)]
    [∀ i, AddCommGroup (Aref i)] [∀ i, Module ℝ (Aref i)]
    [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)]
    [∀ i, ChartedSpace (F i) (H i)] [∀ i, LieGroup (Chart (F i)) ∞ (H i)]
    [ChartedSpace E_L L] [LieGroup (Chart E_L) ∞ L]
    (hC : IsTopologicalDoubleCover C) (hf : ∀ i, Continuous (f i))
    (B_H K_H : ∀ i, Subgroup (H i))
    (eB : B_H = fun i ↦ B[i]) (eK : K_H = fun i ↦ K[i])
    (m_L : BL →* ↥(BL ⊓ KL)) (m : ∀ i, B_H i →* ↥(B_H i ⊓ K_H i))
    (ℓ : B →* Multiplicative V) (ℓH : ∀ i, B_H i →* Multiplicative (A i))
    (r₀ : Finset (V →ₗ[ℝ] ℝ)) (r : ∀ i, Finset (A i →ₗ[ℝ] ℝ))
    (νV : V →ₗ[ℝ] ℂ) (Z : Submodule ℝ V) (d : ∀ i, A i →L[ℝ] V)
    (κ : Representation ℂ (C.preimage K) U)
    [∀ i, Group (Y i)] [∀ i, TopologicalSpace (Y i)] [∀ i, IsTopologicalGroup (Y i)]
    [∀ i, ConnectedSpace (Y i)]
    (C_H : ∀ i, AlgebraicDoubleCover (H i) (Y i))
    (hC_H : ∀ i, IsCoveringMap ((C_H i).proj : Y i → H i))
    (θ_H : ∀ i, MulAut (H i)) (hK : ∀ i, K_H i = cartanFixedSubgroup (θ_H i))
    (hθ_H : ∀ i, ContMDiff (Chart (F i)) (Chart (F i)) ∞ (θ_H i))
    (hθi_H : ∀ i, ContMDiff (Chart (F i)) (Chart (F i)) ∞ (θ_H i).symm)
    [∀ i, ChartedSpace (ET i) (borelThetaIntersection (θ_H i) (B_H i))]
    [∀ i, LieGroup (Chart (ET i)) ∞ (borelThetaIntersection (θ_H i) (B_H i))]
    [∀ i, ChartedSpace (EC i) ((C_H i).preimage (K_H i))]
    [∀ i, LieGroup (Chart (EC i)) ∞ ((C_H i).preimage (K_H i))]
    [∀ i, CompactSpace ((C_H i).preimage (K_H i))]
    [∀ i, DiscreteTopology ((C_H i).preimage (B_H i ⊓ K_H i))]
    [∀ i, IsKilling ℝ (Tangent (F i) (H i))]
    (a_H : ∀ i, LieSubalgebra ℝ (Tangent (F i) (H i)))
    [∀ i, (a_H i).IsCartanSubalgebra]
    [∀ i, IsTriangularizable ℝ (a_H i) (Tangent (F i) (H i))]
    (φ_H : ∀ i, (a_H i).root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Tangent (F i) (H i))
    (rot_H : ∀ i, (a_H i).root → ℝ → (C_H i).preimage (K_H i))
    (hR_H : ∀ i, IsNormalizedRootFamily (IG := Chart (F i)) (IK := Chart (EC i)) (IA := Chart (ET i))
      (C_H i) (B_H i) (K_H i) (B_H i ⊓ K_H i) (θ_H i) (hθ_H i) (hθi_H i) (a_H i) (φ_H i) (rot_H i))
    (mE : ∀ i, (C_H i).preimage (B_H i) →* (C_H i).preimage (B_H i ⊓ K_H i))
    (hmE : ∀ i, Continuous (mE i))
    (hretE : ∀ i, (mE i).comp (Subgroup.inclusion (Subgroup.comap_mono inf_le_left)) =
      MonoidHom.id ((C_H i).preimage (B_H i ⊓ K_H i)))
    (h82b :
      let m' : ∀ i, B[i] →* ↥(B[i] ⊓ K[i]) :=
        cast (congrArg₂ (fun P Q : ∀ i, Subgroup (H i) ↦
          ∀ i, P i →* ↥(P i ⊓ Q i)) eB eK) m
      let ℓ' : ∀ i, B[i] →* Multiplicative (A i) :=
        cast (congrArg (fun P : ∀ i, Subgroup (H i) ↦
          ∀ i, P i →* Multiplicative (A i)) eB) ℓH
      OriginalLeviEquation82b C B L θ u (E_L := E_L) (F := F) (EK := EK)
        hC hf m_L m' ℓ ℓ' r₀ r νV Z d κ
        (fun i α t ↦ (C_H i).proj (rot_H i α t)))
    (covered : ι → Prop) (hcases : ∀ i, OriginalLeviFactorCoverCases C (C_H i) (f i) (covered i))
    (D₀ : V' ≃ₗ[ℝ] V) (Z' : Submodule ℝ V')
    (hZ : Z'.map D₀.toLinearMap = Z)
    (matchComponent : ι ≃ ι') (d' : ∀ j, A' j →ₗ[ℝ] V')
    (S' : ∀ j, Set (A' j →ₗ[ℝ] ℂ))
    (D_ref : ∀ i, Aref i →ₗ[ℝ] A i) (S_ref : ∀ i, Set (Aref i →ₗ[ℝ] ℂ))
    (F_split : ∀ i, A' (matchComponent i) →ₗ[ℝ] A i)
    (F_cov : ∀ i, A' (matchComponent i) →ₗ[ℝ] Aref i)
    (hSquareSplit : ∀ i, ¬ covered i →
      D₀.toLinearMap.comp (d' (matchComponent i)) = (d i).toLinearMap.comp (F_split i))
    (hSquareCov : ∀ i, covered i →
      D₀.toLinearMap.comp (d' (matchComponent i)) = (d i).toLinearMap.comp ((D_ref i).comp (F_cov i)))
    (hSplitSph : ∀ i, ¬ covered i → ∀ η : A i →ₗ[ℝ] ℂ,
      SphericalPrincipalSeriesUnitarizable (F := F i) (B_H i) (K_H i) (m i) (ℓH i) (r i) η ↔
        η.comp (F_split i) ∈ S' (matchComponent i))
    (hCovSph : ∀ i, covered i → ∀ η : Aref i →ₗ[ℝ] ℂ,
      η ∈ S_ref i ↔ η.comp (F_cov i) ∈ S' (matchComponent i))
    (U_G U_G' U_L' : Prop) :
    (let p_L := C.proj.subgroupComap L
     let hcov := preimage_proj_isCoveringMap C L hC
     letI : ChartedSpace E_L L̃ := localHomeomorphPullbackChartedSpace hcov.isLocalHomeomorph
     letI : LieGroup (Chart E_L) ∞ L̃ :=
       localHomeomorphPullback_lieGroup p_L hcov.isLocalHomeomorph
     let κ₀ := κ.comp (L̃.subtype.subgroupComap (C.preimage K))
     let δ₀ := κ₀.comp (Subgroup.inclusion (show B̃L ⊓ K̃L ≤ K̃L from inf_le_right))
     let ℓ₀ := ℓ.comp ((C.proj.comp L̃.subtype).subgroupComap B)
     ∀ (m₀ : B̃L →* ↥(B̃L ⊓ K̃L)), Continuous m₀ →
      (∀ z, m₀ (Subgroup.inclusion inf_le_left z) = z) →
      (p_L.subgroupComap (BL ⊓ KL)).comp m₀ = m_L.comp (p_L.subgroupComap BL) →
      (U_G ↔ normalizedPrincipalSeriesUnitarizable (F := E_L) B̃L K̃L m₀ ℓ₀ δ₀ r₀ νV κ₀)) →
    (U_G' ↔ U_L') →
    (U_L' ↔ (∀ x : Z', (νV (D₀ x)).re = 0) ∧
      ∀ j, ((νV.comp D₀.toLinearMap).comp (d' j)) ∈ S' j) →
    (∀ i, covered i →
      let p := (C_H i).proj
      let h := (hC_H i).isLocalHomeomorph
      letI : ChartedSpace (F i) (Y i) := localHomeomorphPullbackChartedSpace h
      letI : LieGroup (Chart (F i)) ∞ (Y i) := localHomeomorphPullback_lieGroup p h
      RealGenuineSphericalComparison (FE := F i) (C_H i) (B_H i) (K_H i)
        (prescribedRootElements (hR_H i)) (compactRootVectors (hR_H i))
        (mE i) (ℓH i) (r i) (D_ref i) (S_ref i)) →
    (U_G ↔ U_G') := by
  classical
  intro h82a h83a h83b hreal
  subst B_H
  subst K_H
  let p_L := C.proj.subgroupComap L
  let hcov := preimage_proj_isCoveringMap C L hC
  let : ChartedSpace E_L L̃ := localHomeomorphPullbackChartedSpace hcov.isLocalHomeomorph
  let : LieGroup (Chart E_L) ∞ L̃ := localHomeomorphPullback_lieGroup p_L hcov.isLocalHomeomorph
  obtain ⟨hrealFactor, m₀, hm₀, hret₀, hproj₀, ⟨T, hirr⟩, h82⟩ := h82b
  obtain ⟨mF, η, hmF, hconnF, hretF, hprojF, hη, hdata, hsplit, h82⟩ := h82 T hirr
  have hcenter :
      (∀ x : Z, (νV (x : V)).re = 0) ↔ (∀ y : Z', (νV (D₀ y)).re = 0) := by
    constructor
    · intro hz y
      have hy : D₀ y ∈ Z := hZ ▸ (Submodule.mem_map.mpr ⟨y, y.property, rfl⟩)
      exact hz ⟨D₀ y, hy⟩
    · intro hz x
      have hx : (x : V) ∈ Z'.map D₀.toLinearMap := by
        rw [hZ]
        exact x.property
      obtain ⟨y, hy, heq⟩ := Submodule.mem_map.mp hx
      exact (congrArg (fun v : V ↦ (νV v).re) heq).symm.trans (hz ⟨y, hy⟩)
  let η₀ i := νV.comp (d i).toLinearMap
  let η₁ (j : ι') := (νV.comp D₀.toLinearMap).comp (d' j)
  let factor (i : ι) : Prop :=
    let hP := (isTopologicalDoubleCover_doubleCoverPullback C (f i) hC (hf i)).isLocalHomeomorph
    letI : ChartedSpace (F i) (Q[i]) := localHomeomorphPullbackChartedSpace hP
    letI : LieGroup (Chart (F i)) ∞ (Q[i]) := localHomeomorphPullback_lieGroup (D[i]).proj hP
    normalizedPrincipalSeriesUnitarizable (F := F i)
      ((D[i]).preimage (B[i])) ((D[i]).preimage (K[i])) (mF i)
      ((ℓH i).comp ((D[i]).proj.subgroupComap (B[i]))) (T i).toRepresentation (r i) (η₀ i) (η i)
  have hfactor (i : ι) : factor i ↔ η₁ (matchComponent i) ∈ S' (matchComponent i) := by
    by_cases hc : covered i
    · obtain ⟨e, he, hz⟩ := (hcases i).2 hc
      let : ConnectedSpace (Q[i]) := e.symm.surjective.connectedSpace e.symm.continuous
      let : IsIrreducible (T i).toRepresentation := hirr i
      let hP := (isTopologicalDoubleCover_doubleCoverPullback C (f i) hC (hf i)).isLocalHomeomorph
      let hE := (hC_H i).isLocalHomeomorph
      let : ChartedSpace (F i) (Q[i]) := localHomeomorphPullbackChartedSpace hP
      let : LieGroup (Chart (F i)) ∞ (Q[i]) := localHomeomorphPullback_lieGroup (D[i]).proj hP
      let : ChartedSpace (F i) (Y i) := localHomeomorphPullbackChartedSpace hE
      let : LieGroup (Chart (F i)) ∞ (Y i) := localHomeomorphPullback_lieGroup (C_H i).proj hE
      have hunit : factor i ↔ (η₀ i).comp (D_ref i) ∈ S_ref i :=
        originalLeviNonsplitFactor_iff_of_realCorrespondence
          (EG := F i) (EK := EC i) (EQ := EK i) (ET := ET i) (FQ := F i) (FE := F i)
          (C_H i) (hC_H i) (D[i]) e he hz
          (B[i]) (K[i]) (θ_H i) (hK i) (hθ_H i) (hθi_H i) (a_H i) (φ_H i) (rot_H i) (hR_H i)
          (mF i) (mE i) (connQ := hconnF i) (hmE i) (hretF i) (hretE i)
          (ℓH i) (r i) (T i).toRepresentation (η i)
          (hη i) (hdata i inferInstance) (D_ref i) (S_ref i) (hreal i hc) (η₀ i) (hrealFactor i)
      have hparam : ((η₀ i).comp (D_ref i)).comp (F_cov i) = η₁ (matchComponent i) := by
        ext x
        exact congrArg νV (DFunLike.congr_fun (hSquareCov i hc) x).symm
      have hS := hCovSph i hc ((η₀ i).comp (D_ref i))
      rw [hparam] at hS
      constructor
      · intro hu
        exact hS.mp (hunit.mp hu)
      · intro hu
        exact hunit.mpr (hS.mpr hu)
    · have hunit := hsplit i ((hcases i).1 hc)
      have hparam : (η₀ i).comp (F_split i) = η₁ (matchComponent i) := by
        ext x
        exact congrArg νV (DFunLike.congr_fun (hSquareSplit i hc) x).symm
      have hS := hSplitSph i hc (η₀ i)
      rw [hparam] at hS
      constructor
      · intro hu
        exact hS.mp (hunit.mp hu)
      · intro hu
        exact hunit.mpr (hS.mpr hu)
  have hreindex : (∀ i, η₁ (matchComponent i) ∈ S' (matchComponent i)) ↔ ∀ j, η₁ j ∈ S' j := by
    constructor
    · intro h j
      obtain ⟨i, rfl⟩ := matchComponent.surjective j
      exact h i
    · intro h i
      exact h (matchComponent i)
  have h84 :
      ((∀ x : Z, (νV (x : V)).re = 0) ∧ ∀ i, factor i) ↔
      ((∀ x : Z', (νV (D₀ x)).re = 0) ∧ ∀ j, η₁ j ∈ S' j) :=
    and_congr hcenter ((forall_congr' hfactor).trans hreindex)
  have hCoverLevi := h82a m₀ hm₀ hret₀ hproj₀
  constructor
  · intro hu
    exact h83a.mpr (h83b.mpr (h84.mp (h82.mp (hCoverLevi.mp hu))))
  · intro hu
    exact hCoverLevi.mpr (h82.mpr (h84.mpr (h83b.mp (h83a.mp hu))))

end MatchedLevis

end Langlands.RealCoveringGroups
