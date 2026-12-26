import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviFullFactorUnitarity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLinearLeviProductUnitarity

/-! # The split centre and simple factors of the two Levi subgroups -/

noncomputable section

open LieAlgebra LieGroups LieModule RealCoveringGroup Representation Topology
open scoped Classical ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "VectorChart" E:arg => 𝓘(ℝ, E)
local notation "TangentOf" E:arg G:arg => GroupLieAlgebra (VectorChart E) G

attribute [local instance] tangentFiniteDimensional realVectorGroupChartedSpace realVectorGroupLieGroup
attribute [local instance 100] LieRing.ofAssociativeRing

variable {J G : Type} [Fintype J] [DecidableEq J]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  (B L : Subgroup G) (θ : MulAut G)
  {Hreal : J → Type} [∀ i, Group (Hreal i)] [∀ i, TopologicalSpace (Hreal i)]
  [∀ i, IsTopologicalGroup (Hreal i)] [∀ i, T2Space (Hreal i)] [∀ i, ConnectedSpace (Hreal i)]
  (u : ∀ i, Hreal i →* L)

set_option quotPrecheck false in
local notation "K" => cartanFixedSubgroup θ
set_option quotPrecheck false in
local notation "BL" => B.subgroupOf L
set_option quotPrecheck false in
local notation "KL" => (K).subgroupOf L
set_option quotPrecheck false in
local notation "f" => (fun i ↦ L.subtype.comp (u i))

set_option backward.isDefEq.respectTransparency false in
set_option backward.inferInstanceAs.wrap false in
set_option maxHeartbeats 16000000 in
set_option synthInstance.maxHeartbeats 300000 in
/-- Adjoining the split centre to the simple factors gives the product criteria
for both the linear principal series and its genuine counterpart. On the linear
side the pullbacks are spherical. On the covering side the compact type is
restricted to each pullback.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem originalLevi_linear_and_covering_criteria
    {LeviModel LeviBorelModel LeviCompactModel V EndA : Type}
    [NormedAddCommGroup LeviModel] [NormedSpace ℝ LeviModel] [CompleteSpace LeviModel] [FiniteDimensional ℝ LeviModel]
    [NormedAddCommGroup LeviBorelModel] [NormedSpace ℝ LeviBorelModel] [FiniteDimensional ℝ LeviBorelModel] [CompleteSpace LeviBorelModel]
    [NormedAddCommGroup LeviCompactModel] [NormedSpace ℝ LeviCompactModel] [FiniteDimensional ℝ LeviCompactModel]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedRing EndA] [NormedAlgebra ℝ EndA] [CompleteSpace EndA]
    (hML : B ⊓ K ≤ L)
    [ChartedSpace LeviModel L] [LieGroup 𝓘(ℝ, LeviModel) ∞ L]
    [HasCentralRadical ℝ (GroupLieAlgebra 𝓘(ℝ, LeviModel) L)]
    [ChartedSpace LeviBorelModel (B.subgroupOf L)] [LieGroup 𝓘(ℝ, LeviBorelModel) ∞ (B.subgroupOf L)]
    [ChartedSpace LeviCompactModel ((K).subgroupOf L)] [LieGroup 𝓘(ℝ, LeviCompactModel) ∞ ((K).subgroupOf L)]
    [CompactSpace ((K).subgroupOf L)] [Finite ↥(B.subgroupOf L ⊓ (K).subgroupOf L)]
    (matrixLevi : L →* EndAˣ) (matrixLeviSmooth : ContMDiff 𝓘(ℝ, LeviModel) 𝓘(ℝ, EndA) ∞ matrixLevi)
    (matrixLeviInjective : Function.Injective matrixLevi)
    (jL : J ≃ {I' : LieIdeal ℝ (derivedSeries ℝ (GroupLieAlgebra 𝓘(ℝ, LeviModel) L) 1) // IsAtom I'})
    (aL : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, LeviModel) L)) [aL.IsCartanSubalgebra]
    (haLab : ∀ X ∈ aL, ∀ Y ∈ aL, ⁅X, Y⁆ = 0)
    (hM_L : B.subgroupOf L ⊓ (K).subgroupOf L = Subgroup.centralizer
      (exponentialSubgroup (M := 𝓘(ℝ, LeviModel)) aL.toSubmodule : Set L) ⊓ (K).subgroupOf L)
    (hBS : ∀ g : L, ∃ b : B.subgroupOf L,
      ∃ s : Subgroup.connectedComponentOfOne L, (b : L) * (s : L) = g)
    (m_L : B.subgroupOf L →* ↥(B.subgroupOf L ⊓ (K).subgroupOf L))
    [SimplyConnectedSpace m_L.ker] [LocallyPathConnectedSpace m_L.ker]
    (hm_L : Continuous m_L) (hret_L : ∀ z, m_L (Subgroup.inclusion inf_le_left z) = z)
    (b_L : L → B.subgroupOf L) (k_L : L → (K).subgroupOf L)
    (hb_L : ContMDiff 𝓘(ℝ, LeviModel) 𝓘(ℝ, LeviBorelModel) ∞ b_L)
    (hk_L : ContMDiff 𝓘(ℝ, LeviModel) 𝓘(ℝ, LeviCompactModel) ∞ k_L)
    (hBK_L : ∀ g : L, (b_L g : L) * (k_L g : L) = g ∧ m_L (b_L g) = 1)
    (ℓ : B →* Multiplicative V) (r₀ : Finset (V →ₗ[ℝ] ℝ)) (νV : V →ₗ[ℝ] ℂ)
    (hℓ_L : ContMDiff 𝓘(ℝ, LeviBorelModel) 𝓘(ℝ, V) ∞
      (fun x : B.subgroupOf L ↦ (ℓ (L.subtype.subgroupComap B x)).toAdd))
    (hsurj_L : Function.Surjective (mfderiv 𝓘(ℝ, LeviBorelModel) 𝓘(ℝ, V)
      (fun x : B.subgroupOf L ↦ (ℓ (L.subtype.subgroupComap B x)).toAdd) 1))
    (htrace_L : ∀ x : GroupLieAlgebra 𝓘(ℝ, LeviBorelModel) (B.subgroupOf L), (∑ α ∈ r₀, α)
      (mfderiv 𝓘(ℝ, LeviBorelModel) 𝓘(ℝ, V) (fun y : B.subgroupOf L ↦ (ℓ (L.subtype.subgroupComap B y)).toAdd) 1 x)
        = LinearMap.trace ℝ _ (LieAlgebra.ad ℝ _ x))
    (Z : Submodule ℝ V) (uZ : Multiplicative Z →* L)
    (huZ : ContMDiff (VectorChart Z) (VectorChart LeviModel) ∞ uZ)
    (huZi : Function.Injective uZ) (huZd : Function.Injective (homLieHom uZ huZ))
    (huZRange : (homLieHom uZ huZ).toLinearMap.range =
      (center ℝ (TangentOf LeviModel L)).toSubmodule)
    (hZAbelian : IsLieAbelian (TangentOf Z (Multiplicative Z)))
    (hZCartan : ∀ X, homLieHom uZ huZ X ∈ aL)
    (hBZ : B.comap (L.subtype.comp uZ) = ⊤) (hKZ : (K).comap (L.subtype.comp uZ) = ⊥)
    (hlogZ : ∀ b : B.comap (L.subtype.comp uZ),
      (ℓ ((L.subtype.comp uZ).subgroupComap B b)).toAdd = ((b : Multiplicative Z).toAdd : V))
    {FactorModel F_B F_K A_H : J → Type}
    [∀ i, NormedAddCommGroup (FactorModel i)] [∀ i, NormedSpace ℝ (FactorModel i)]
    [∀ i, CompleteSpace (FactorModel i)] [∀ i, FiniteDimensional ℝ (FactorModel i)]
    [∀ i, NormedAddCommGroup (F_B i)] [∀ i, NormedSpace ℝ (F_B i)]
    [∀ i, FiniteDimensional ℝ (F_B i)] [∀ i, CompleteSpace (F_B i)]
    [∀ i, NormedAddCommGroup (F_K i)] [∀ i, NormedSpace ℝ (F_K i)]
    [∀ i, FiniteDimensional ℝ (F_K i)]
    [∀ i, NormedAddCommGroup (A_H i)] [∀ i, NormedSpace ℝ (A_H i)] [∀ i, FiniteDimensional ℝ (A_H i)]
    [∀ i, ChartedSpace (FactorModel i) (Hreal i)] [∀ i, LieGroup 𝓘(ℝ, FactorModel i) ∞ (Hreal i)]
    (B_H K_H : ∀ i, Subgroup (Hreal i))
    (eB : B_H = fun i ↦ B.comap (f i)) (eK : K_H = fun i ↦ (K).comap (f i))
    [∀ i, ChartedSpace (F_B i) (B_H i)] [∀ i, LieGroup 𝓘(ℝ, F_B i) ∞ (B_H i)]
    [∀ i, ChartedSpace (F_K i) (K_H i)] [∀ i, LieGroup 𝓘(ℝ, F_K i) ∞ (K_H i)]
    [∀ i, CompactSpace (K_H i)] [∀ i, Finite ↥(B_H i ⊓ K_H i)]
    [∀ i, Finite (u i).ker]
    (hu : ∀ i, ContMDiff (VectorChart (FactorModel i)) (VectorChart LeviModel) ∞ (u i))
    (hui : ∀ i, Function.Injective (homLieHom (u i) (hu i)))
    (huRange : ∀ i, (homLieHom (u i) (hu i)).toLinearMap.range =
      (jL i).val.toSubmodule.map (derivedSeries ℝ (TangentOf LeviModel L) 1).incl.toLinearMap)
    (aH : ∀ i, LieSubalgebra ℝ (TangentOf (FactorModel i) (Hreal i)))
    [∀ i, (aH i).IsCartanSubalgebra]
    (haF : ∀ i, aH i ≤ aL.comap (homLieHom (u i) (hu i)))
    (hcen : ∀ i : J, Finite (Subgroup.center (Hreal i)))
    (hcentK : ∀ i : J, Subgroup.center (Hreal i) ≤ K_H i)
    (hM_H : ∀ i : J, B_H i ⊓ K_H i = Subgroup.centralizer
      (exponentialSubgroup (M := 𝓘(ℝ, FactorModel i)) (aH i).toSubmodule :
        Set (Hreal i)) ⊓ K_H i)
    (m : ∀ i, B_H i →* ↥(B_H i ⊓ K_H i))
    [∀ i, SimplyConnectedSpace (m i).ker] [∀ i, LocallyPathConnectedSpace (m i).ker]
    (hm_H : ∀ i, Continuous (m i))
    (hret_H : ∀ i x, m i (Subgroup.inclusion inf_le_left x) = x)
    (bH : ∀ i, Hreal i → B_H i) (kH : ∀ i, Hreal i → K_H i)
    (hbH : ∀ i, ContMDiff 𝓘(ℝ, FactorModel i) 𝓘(ℝ, F_B i) ∞ (bH i))
    (hkH : ∀ i, ContMDiff 𝓘(ℝ, FactorModel i) 𝓘(ℝ, F_K i) ∞ (kH i))
    (hBK_H : ∀ i (x : Hreal i), (bH i x : Hreal i) * (kH i x : Hreal i) = x ∧ m i (bH i x) = 1)
    (ℓH : ∀ i, B_H i →* Multiplicative (A_H i))
    (rH : ∀ i, Finset (A_H i →ₗ[ℝ] ℝ)) (d : ∀ i, A_H i →L[ℝ] V)
    (hlog : ∀ i (b : B_H i), d i (ℓH i b).toAdd =
      (ℓ (((f i).subgroupComap B) (Subgroup.inclusion (show B_H i ≤ B.comap (f i) from
        (congrFun eB i).le) b))).toAdd)
    (hℓH : ∀ i, ContMDiff 𝓘(ℝ, F_B i) 𝓘(ℝ, A_H i) ∞ (fun b : B_H i ↦ (ℓH i b).toAdd))
    (hsurj_H : ∀ i, Function.Surjective (mfderiv 𝓘(ℝ, F_B i) 𝓘(ℝ, A_H i) (fun b : B_H i ↦ (ℓH i b).toAdd) 1))
    (htrace_H : ∀ i (x : GroupLieAlgebra 𝓘(ℝ, F_B i) (B_H i)), (∑ α ∈ rH i, α)
      (mfderiv 𝓘(ℝ, F_B i) 𝓘(ℝ, A_H i) (fun b : B_H i ↦ (ℓH i b).toAdd) 1 x) =
        LinearMap.trace ℝ _ (LieAlgebra.ad ℝ _ x)) :
    (∀ [Finite ↥(B ⊓ K)] (_ : ∀ x : ↥(B ⊓ K), x ^ 2 = 1) (κ : Representation ℂ K ℂ),
      (∀ x : (Subgroup.connectedComponentOfOne G).comap (K).subtype, κ (x : K) = 1) →
      let κ₀ := κ.comp (L.subtype.subgroupComap K)
      let δ₀ := κ₀.comp (Subgroup.inclusion (show BL ⊓ KL ≤ KL from inf_le_right))
      let ℓ₀ := ℓ.comp (L.subtype.subgroupComap B)
      normalizedPrincipalSeriesUnitarizable (F := LeviModel) BL KL m_L ℓ₀ δ₀ r₀ νV κ₀ ↔
        (∀ x : Z, (νV (x : V)).re = 0) ∧ ∀ i, SphericalPrincipalSeriesUnitarizable
          (F := FactorModel i) (B_H i) (K_H i) (m i) (ℓH i) (rH i) (νV.comp (d i).toLinearMap)) ∧
    ∀ {X E_KC U AmbientRoot : Type} {I : J → Type}
    [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X]
    [NormedAddCommGroup E_KC] [NormedSpace ℝ E_KC] [FiniteDimensional ℝ E_KC]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedSpace ℝ U]
    [IsScalarTower ℝ ℂ U] [Module.Finite ℂ U]
    (C : AlgebraicDoubleCover G X) (hC : IsTopologicalDoubleCover C)
    [ChartedSpace E_KC (C.preimage K)] [LieGroup 𝓘(ℝ, E_KC) ∞ (C.preimage K)]
    {V_A W_A : Type} {V_H W_H : J → Type}
    [AddCommGroup V_A] [Module ℝ V_A]
    [AddCommGroup W_A] [Module ℝ W_A]
    [∀ i, AddCommGroup (V_H i)] [∀ i, Module ℝ (V_H i)]
    [∀ i, AddCommGroup (W_H i)] [∀ i, Module ℝ (W_H i)]
    (ambientRootSystem : RootPairing AmbientRoot ℝ V_A W_A)
    (factorRootSystem : ∀ i : J, RootPairing (I i) ℝ (V_H i) (W_H i))
    [∀ i : J, Finite (I i)]
    [∀ i, (factorRootSystem i).IsCrystallographic] [∀ i, (factorRootSystem i).IsReduced] [∀ i, (factorRootSystem i).IsRootSystem]
    (ΔH : ∀ i, (factorRootSystem i).Base)
    (factorRootHom : ∀ i : J, I i → RealSL 2 →* Hreal i)
    (ambientRootHom : AmbientRoot → RealSL 2 →* G)
    (rootMap : ∀ i, (ΔH i).support → AmbientRoot)
    (hSL₂ : ∀ i (a : (ΔH i).support), (f i).comp (factorRootHom i a) = ambientRootHom (rootMap i a))
    (hdFactor : ∀ i : J, Function.Injective (d i))
    (hreal : ∀ (i : J) (x : A_H i), (νV (d i x)).im = 0)
    (κ : Representation ℂ (C.preimage K) U)
    (hκ : letI := complexModuleReal U; letI := complexModuleScalarTower U
      IsSmoothFiniteRepresentation (I := 𝓘(ℝ, E_KC)) inferInstance κ)
    (hgenκ : (preimageCover C K).IsGenuine κ)
    (hirrκ : IsIrreducible (κ.comp ((C.preimage B).comap (C.preimage K).subtype).subtype))
    (hRot : ∀ i : J,
      let connectedCover := Subgroup.connectedComponentOfOne (doubleCoverPullbackSubgroup C (f i))
      let π := (doubleCoverPullback C (f i)).proj.comp connectedCover.subtype
      ∃ (γ : I i → ℝ → (K_H i).comap π) (endR : I i → ↥((B_H i).comap π ⊓ (K_H i).comap π)),
        (∀ a, Continuous (γ a)) ∧ (∀ a, γ a 0 = 1) ∧
        (∀ a s t, γ a (s + t) = γ a s * γ a t) ∧ (∀ a, γ a (4 * Real.pi) = 1) ∧
        Subgroup.closure (Set.range fun z : I i × ℝ ↦ γ z.1 z.2) = ⊤ ∧
        (∀ a t, π (γ a t) = factorRootHom i a (sl2Rotation t)) ∧
        (∀ a, Subgroup.inclusion inf_le_right (endR a) = γ a Real.pi) ∧
        (∀ a b, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ t : ℝ,
          γ b (Real.pi / 2) * γ a t * (γ b (Real.pi / 2))⁻¹ =
            γ ((factorRootSystem i).reflectionPerm b a) (ε * t)) ∧
        Subgroup.closure (Set.range fun a ↦ factorRootHom i a (-1)) = B_H i ⊓ K_H i)
    (ξ : AmbientRoot → ℝ → C.preimage K)
    (hsξ : ∀ a, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E_KC) ∞ (ξ a))
    (hξ₀ : ∀ a, ξ a 0 = 1)
    (hξneg : ∀ a t, ξ a (-t) = (ξ a t)⁻¹)
    (hξproj : ∀ a t, C.proj (ξ a t) = ambientRootHom a (sl2Rotation t))
    (hquarter : ∀ a b, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ t : ℝ,
      ξ b (Real.pi / 2) * ξ a t * (ξ b (Real.pi / 2))⁻¹ =
        ξ (ambientRootSystem.reflectionPerm b a) (ε * t))
    (hκlevel : letI := complexModuleReal U; letI := complexModuleScalarTower U
      HasRepresentationLevelAtMost inferInstance κ hκ
        (fun j ↦ rootCompactGenerator (I := 𝓘(ℝ, E_KC)) (ξ j) (hξ₀ j)) (1 / 2))
    (hκend : ∀ j, ¬ Module.End.HasEigenvalue (κ (ξ j Real.pi)) (-1))
    (hsq : ∀ (i : J) (x : ↥(B_H i ⊓ K_H i)), x ^ 2 = 1)
    (hlift : ∀ (i : J) (x : C.preimage (B ⊓ K)), ∃ a : Hreal i ≃ₜ* Hreal i, ∀ y,
      f i (a y) = C.proj (x : X) * f i y * (C.proj (x : X))⁻¹)
    (hξconj : ∀ (x : C.preimage (B ⊓ K)) j,
      (∀ t, (C.proj (x : X))⁻¹ * C.proj (ξ j t) * C.proj (x : X) = C.proj (ξ j t)) ∨
        (∀ t, (C.proj (x : X))⁻¹ * C.proj (ξ j t) * C.proj (x : X) = C.proj (ξ j (-t))))
    (hclass : ∀ i : J, ConnectedSpace (doubleCoverPullbackSubgroup C (f i)) ∨
      ∃ s : Hreal i →* doubleCoverPullbackSubgroup C (f i), Continuous s ∧
        (doubleCoverPullback C (f i)).proj.comp s = MonoidHom.id _),
    let m' : ∀ i, B.comap (f i) →* ↥(B.comap (f i) ⊓ (K).comap (f i)) :=
      cast (congrArg₂ (fun P Q : ∀ i, Subgroup (Hreal i) ↦
        ∀ i, P i →* ↥(P i ⊓ Q i)) eB eK) m
    let ℓ' : ∀ i, B.comap (f i) →* Multiplicative (A_H i) :=
      cast (congrArg (fun P : ∀ i, Subgroup (Hreal i) ↦
        ∀ i, P i →* Multiplicative (A_H i)) eB) ℓH
    OriginalLeviEquation82b C B L θ u (E_L := LeviModel) (F := FactorModel) (EK := F_K)
      hC (fun i ↦ continuous_subtype_val.comp (hu i).continuous)
      m_L m' ℓ ℓ' r₀ rH νV Z d κ (fun i α t ↦ factorRootHom i α (sl2Rotation t)) := by
  classical
  subst eB
  subst eK
  let (i : J) : DiscreteTopology ↥(B.comap (f i) ⊓ (K).comap (f i)) := Finite.instDiscreteTopology
  let : CompleteSpace Z := FiniteDimensional.complete ℝ Z
  let : ChartedSpace Z (Multiplicative Z) := realVectorGroupChartedSpace Z
  let : LieGroup (VectorChart Z) ∞ (Multiplicative Z) := realVectorGroupLieGroup Z
  let : IsTopologicalGroup (Multiplicative Z) := topologicalGroup_of_lieGroup (VectorChart Z) ∞
  let BZ := B.comap (L.subtype.comp uZ)
  let KZ := (K).comap (L.subtype.comp uZ)
  have hBZ_top : BZ = ⊤ := hBZ
  have hKZ_bot : KZ = ⊥ := hKZ
  let : Fact (IsOpen (BZ : Set (Multiplicative Z))) := ⟨by rw [hBZ_top]; exact isOpen_univ⟩
  let : DiscreteTopology KZ := by rw [hKZ_bot]; infer_instance
  let cBZ : ChartedSpace Z BZ := openSubgroupChartedSpace BZ
  let lBZ : LieGroup (VectorChart Z) ∞ BZ := openSubgroupLieGroup (VectorChart Z) BZ
  let cKZ : ChartedSpace (Fin 0 → ℝ) KZ := ChartedSpace.ofDiscreteTopology
  have hZData := splitCentralVectorGroup_inducingData (V := V) Z BZ KZ hBZ_top hKZ_bot
  obtain ⟨lKZ, hcompactZ, hfiniteZ, hmZ, hretZ, hbZ, hkZ, hBKZ, hℓZ, _, hsurjZ, htraceB_Z, hscZ, hlpZ⟩ := hZData
  let mZ : BZ →* ↥(BZ ⊓ KZ) := 1
  let bZ (x : Multiplicative Z) : BZ := ⟨x, hBZ_top.symm ▸ Subgroup.mem_top x⟩
  let kZ (_ : Multiplicative Z) : KZ := 1
  let H' (i : Option J) := i.elim (Multiplicative Z) Hreal
  let F' (i : Option J) := i.elim (β := Type) Z FactorModel
  let J' (i : Option J) := i.elim (β := Type) Z F_B
  let W' (i : Option J) := i.elim (Fin 0 → ℝ) F_K
  let A' (i : Option J) := i.elim (β := Type) Z A_H
  let groupH' (i : Option J) : Group (H' i) := by cases i <;> dsimp [H'] <;> infer_instance
  let (i : Option J) : TopologicalSpace (H' i) := by cases i <;> dsimp [H'] <;> infer_instance
  let (i : Option J) : IsTopologicalGroup (H' i) := by cases i <;> dsimp [H'] <;> infer_instance
  let (i : Option J) : T2Space (H' i) := by cases i <;> dsimp [H'] <;> infer_instance
  let (i : Option J) : ConnectedSpace (H' i) := by
    cases i with
    | none => exact inferInstanceAs (ConnectedSpace Z)
    | some i => exact inferInstanceAs (ConnectedSpace (Hreal i))
  let (i : Option J) : NormedAddCommGroup (F' i) := by cases i <;> dsimp [F'] <;> infer_instance
  let (i : Option J) : NormedSpace ℝ (F' i) := by cases i <;> dsimp [F'] <;> infer_instance
  let (i : Option J) : FiniteDimensional ℝ (F' i) := by cases i <;> dsimp [F'] <;> infer_instance
  let (i : Option J) : NormedAddCommGroup (J' i) := by cases i <;> dsimp [J'] <;> infer_instance
  let (i : Option J) : NormedSpace ℝ (J' i) := by cases i <;> dsimp [J'] <;> infer_instance
  let (i : Option J) : FiniteDimensional ℝ (J' i) := by cases i <;> dsimp [J'] <;> infer_instance
  let (i : Option J) : NormedAddCommGroup (W' i) := by cases i <;> dsimp [W'] <;> infer_instance
  let (i : Option J) : NormedSpace ℝ (W' i) := by cases i <;> dsimp [W'] <;> infer_instance
  let (i : Option J) : FiniteDimensional ℝ (W' i) := by cases i <;> dsimp [W'] <;> infer_instance
  let (i : Option J) : NormedAddCommGroup (A' i) := by cases i <;> dsimp [A'] <;> infer_instance
  let (i : Option J) : NormedSpace ℝ (A' i) := by cases i <;> dsimp [A'] <;> infer_instance
  let (i : Option J) : FiniteDimensional ℝ (A' i) := by cases i <;> dsimp [A'] <;> infer_instance
  let (i : Option J) : CompleteSpace (F' i) := by cases i <;> dsimp [F'] <;> infer_instance
  let (i : Option J) : ChartedSpace (F' i) (H' i) :=
    Option.rec (motive := fun i ↦ ChartedSpace (F' i) (H' i))
      (realVectorGroupChartedSpace Z) (fun j ↦ inferInstanceAs (ChartedSpace (FactorModel j) (Hreal j))) i
  let (i : Option J) : LieGroup (VectorChart (F' i)) ∞ (H' i) :=
    Option.rec (motive := fun i ↦ LieGroup (VectorChart (F' i)) ∞ (H' i))
      (realVectorGroupLieGroup Z) (fun j ↦ inferInstanceAs (LieGroup (VectorChart (FactorModel j)) ∞ (Hreal j))) i
  let : SimplyConnectedSpace (Multiplicative Z) := inferInstanceAs (SimplyConnectedSpace Z)
  let : LocallyPathConnectedSpace (Multiplicative Z) := inferInstanceAs (LocallyPathConnectedSpace Z)
  let : IsAddTorsionFree Z := IsAddTorsionFree.of_isTorsionFree ℝ Z
  let : IsMulTorsionFree (H' none) := inferInstanceAs (IsMulTorsionFree (Multiplicative Z))
  let g (i : Option J) : @MonoidHom (H' i) L (groupH' i).toMulOneClass.toMulOne _ := by
    cases i with | none => exact uZ | some j => exact u j
  have hg (i : Option J) : ContMDiff (VectorChart (F' i)) (VectorChart LeviModel) ∞ (g i) := by
    cases i with | none => exact huZ | some j => exact hu j
  let (i : Option J) : Finite (g i).ker := by
    cases i with
    | none =>
      change Finite uZ.ker
      rw [MonoidHom.ker_eq_bot _ huZi]
      infer_instance
    | some i => exact inferInstanceAs (Finite (u i).ker)
  have hgi (i : Option J) : Function.Injective (homLieHom (g i) (hg i)) := by
    cases i with | none => exact huZd | some j => exact hui j
  have hgRange (i : Option J) : (homLieHom (g i) (hg i)).toLinearMap.range =
      i.elim (LieAlgebra.center ℝ (TangentOf LeviModel L)).toSubmodule
        (fun k ↦ (jL k).val.toSubmodule.map (derivedSeries ℝ (TangentOf LeviModel L) 1).incl.toLinearMap) := by
    cases i with | none => exact huZRange | some j => exact huRange j
  let T_Z := TangentOf Z (Multiplicative Z)
  let : IsLieAbelian T_Z := hZAbelian
  let a' (i : Option J) : LieSubalgebra ℝ (TangentOf (F' i) (H' i)) :=
    Option.rec (motive := fun i ↦ LieSubalgebra ℝ (TangentOf (F' i) (H' i)))
      (⊤ : LieSubalgebra ℝ T_Z) aH i
  let (i : Option J) : (a' i).IsCartanSubalgebra := by
    cases i with
    | none => exact inferInstanceAs ((⊤ : LieSubalgebra ℝ T_Z).IsCartanSubalgebra)
    | some i => exact inferInstanceAs ((aH i).IsCartanSubalgebra)
  have ha'_L (i : Option J) : a' i ≤ aL.comap (homLieHom (g i) (hg i)) := by
    cases i with
    | none => exact fun x _ ↦ hZCartan x
    | some i => exact haF i
  let B' (i : Option J) := B.comap (L.subtype.comp (g i))
  let K' (i : Option J) := (K).comap (L.subtype.comp (g i))
  let (i : Option J) : ChartedSpace (J' i) (B' i) :=
    Option.rec (motive := fun i ↦ ChartedSpace (J' i) (B' i))
      cBZ (fun j ↦ inferInstanceAs (ChartedSpace (F_B j) ((B.comap (f j))))) i
  let (i : Option J) : ChartedSpace (W' i) (K' i) :=
    Option.rec (motive := fun i ↦ ChartedSpace (W' i) (K' i))
      cKZ (fun j ↦ inferInstanceAs (ChartedSpace (F_K j) (((K).comap (f j))))) i
  let (i : Option J) : LieGroup (VectorChart (J' i)) ∞ (B' i) :=
    Option.rec (motive := fun i ↦ LieGroup (VectorChart (J' i)) ∞ (B' i))
      lBZ (fun j ↦ inferInstanceAs (LieGroup (VectorChart (F_B j)) ∞ ((B.comap (f j))))) i
  let (i : Option J) : LieGroup (VectorChart (W' i)) ∞ (K' i) :=
    Option.rec (motive := fun i ↦ LieGroup (VectorChart (W' i)) ∞ (K' i))
      lKZ (fun j ↦ inferInstanceAs (LieGroup (VectorChart (F_K j)) ∞ (((K).comap (f j))))) i
  let (i : Option J) : CompactSpace (K' i) := by
    cases i with
    | none => exact hcompactZ
    | some i => exact inferInstanceAs (CompactSpace (((K).comap (f i))))
  let (i : Option J) : Finite ↥(B' i ⊓ K' i) := by
    cases i with
    | none => exact hfiniteZ
    | some i => exact inferInstanceAs (Finite ↥((B.comap (f i)) ⊓ ((K).comap (f i))))
  let (i : Option J) : DiscreteTopology ↥(B' i ⊓ K' i) := Finite.instDiscreteTopology
  let m' : ∀ (i : Option J), B' i →* ↥(B' i ⊓ K' i) :=
    Option.rec mZ m
  let b' : ∀ (i : Option J), H' i → B' i :=
    Option.rec bZ bH
  let k' : ∀ (i : Option J), H' i → K' i :=
    Option.rec kZ kH
  let ℓ' : ∀ (i : Option J), B' i →* Multiplicative (A' i) :=
    Option.rec BZ.subtype ℓH
  let r' : ∀ i, Finset (A' i →ₗ[ℝ] ℝ) := fun i ↦ by
    cases i with
    | none => exact ∅
    | some i => exact rH i
  let d' : ∀ i, A' i →L[ℝ] V := fun i ↦ by
    cases i with
    | none => exact Z.subtypeL
    | some i => exact d i
  let (i : Option J) : SimplyConnectedSpace (m' i).ker := by
    cases i with
    | none => exact hscZ
    | some i => exact inferInstanceAs (SimplyConnectedSpace (m i).ker)
  let (i : Option J) : LocallyPathConnectedSpace (m' i).ker := by
    cases i with
    | none => exact hlpZ
    | some i => exact inferInstanceAs (LocallyPathConnectedSpace (m i).ker)
  let (i : Option J) : ConnectedSpace (m' i).ker := by
    let : SimplyConnectedSpace (m' i).ker := inferInstance
    infer_instance
  have hm' : ∀ (i : Option J), Continuous (m' i) :=
    Option.rec hmZ hm_H
  have hret' : ∀ (i : Option J) (z : ↥(B' i ⊓ K' i)), m' i (Subgroup.inclusion inf_le_left z) = z :=
    Option.rec hretZ hret_H
  have hb' : ∀ (i : Option J), ContMDiff (VectorChart (F' i)) (VectorChart (J' i)) ∞ (b' i) :=
    Option.rec hbZ hbH
  have hk' : ∀ (i : Option J), ContMDiff (VectorChart (F' i)) (VectorChart (W' i)) ∞ (k' i) :=
    Option.rec hkZ hkH
  have hBK' : ∀ (i : Option J) (x : H' i), (b' i x).val * (k' i x).val = x ∧ m' i (b' i x) = 1 :=
    Option.rec hBKZ hBK_H
  have hℓ' : ∀ (i : Option J), ContMDiff (VectorChart (J' i)) (VectorChart (A' i)) ∞ (fun b : B' i ↦ (ℓ' i b).toAdd) :=
    Option.rec hℓZ hℓH
  have hlog' : ∀ (i : Option J) (b : B' i), d' i (ℓ' i b).toAdd = (ℓ ((L.subtype.comp (g i)).subgroupComap B b)).toAdd :=
    Option.rec (fun b ↦ (hlogZ b).symm) hlog
  have hsurj' : ∀ (i : Option J), Function.Surjective
      (mfderiv (VectorChart (J' i)) (VectorChart (A' i)) (fun b : B' i ↦ (ℓ' i b).toAdd) 1) :=
    Option.rec hsurjZ hsurj_H
  have htrace' (i : Option J) (x : TangentOf (J' i) (B' i)) : (∑ α ∈ r' i, α)
      (mfderiv (VectorChart (J' i)) (VectorChart (A' i)) (fun b : B' i ↦ (ℓ' i b).toAdd) 1 x) =
        LinearMap.trace ℝ _ (LieAlgebra.ad ℝ _ x) := by
    cases i with
    | none =>
      rw [show r' none = ∅ from rfl, Finset.sum_empty, LinearMap.zero_apply]
      exact (htraceB_Z x).symm
    | some i => exact htrace_H i x

  have hfin : ∀ (i : Option J), i ≠ none → Finite (Subgroup.center (H' i)) :=
    Option.rec (fun hi ↦ (hi rfl).elim) (fun i _ ↦ hcen i)
  have hcent : ∀ (i : Option J), i ≠ none → Subgroup.center (H' i) ≤ K' i :=
    Option.rec (fun hi ↦ (hi rfl).elim) (fun i _ ↦ hcentK i)
  have hMH (i : Option J) : B' i ⊓ K' i = Subgroup.centralizer
      (exponentialSubgroup (M := VectorChart (F' i)) (a' i).toSubmodule : Set (H' i)) ⊓ K' i := by
    cases i with
    | none =>
      have hk : K' none = ⊥ := hKZ_bot
      rw [hk, inf_bot_eq, inf_bot_eq]
    | some i => exact hM_H i
  constructor
  · intro _ hsq κ hκ κ₀ δ₀ ℓ₀
    let : DiscreteTopology ↥(BL ⊓ KL) := Finite.instDiscreteTopology
    obtain ⟨comm, q, hq, hOpen, hqs, hqcover, _, _, _, hqB, hqK⟩ :=
      exists_levi_product_of_base_simpleIdeals (E' := F') (G' := H')
        matrixLevi matrixLeviSmooth matrixLeviInjective jL g hg huZi hfin BL KL m_L hm_L hret_L B' K'
        m' b' k' hBK' (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hcent aL a' haLab hgi hgRange ha'_L hMH hM_L
    let L₀ := Subgroup.connectedComponentOfOne L
    let : Fact (IsOpen (L₀ : Set L)) := ⟨hOpen⟩
    let pB := factorProductSubgroupMap L₀ BL q B' hqB
    have hlogB (i : Option J) (x : B' i) :
        (ℓ₀ (pB (Pi.mulSingle i x))).toAdd = d' i (ℓ' i x).toAdd := by
      have hcoord : (pB (Pi.mulSingle i x) : L) = g i (x : H' i) :=
        (factorProductSubgroupMap_mulSingle_coe_of_coordinate L₀ BL q B' hqB i x).trans
          ((DFunLike.congr_fun hq (Pi.mulSingle i (x : H' i))).trans
            (MonoidHom.noncommPiCoprod_mulSingle g (hcomm := comm) i x))
      have he : L.subtype.subgroupComap B (pB (Pi.mulSingle i x)) =
          (L.subtype.comp (g i)).subgroupComap B x :=
        Subtype.ext (congrArg (fun y : L ↦ (y : G)) hcoord)
      exact (congrArg (fun y : B ↦ (ℓ y).toAdd) he).trans (hlog' i x).symm
    let : ChartedSpace LeviBorelModel (B.comap L.subtype) := ‹ChartedSpace LeviBorelModel BL›
    let : LieGroup (VectorChart LeviBorelModel) ∞ (B.comap L.subtype) := ‹LieGroup (VectorChart LeviBorelModel) ∞ BL›
    let : ChartedSpace LeviCompactModel ((K).comap L.subtype) := ‹ChartedSpace LeviCompactModel KL›
    let : LieGroup (VectorChart LeviCompactModel) ∞ ((K).comap L.subtype) := ‹LieGroup (VectorChart LeviCompactModel) ∞ KL›
    let : CompactSpace ((K).comap L.subtype) := ‹CompactSpace KL›
    let : Finite ↥(B.comap L.subtype ⊓ (K).comap L.subtype) := ‹Finite ↥(BL ⊓ KL)›
    let mL : B.comap L.subtype →* ↥(B.comap L.subtype ⊓ (K).comap L.subtype) := m_L
    let : SimplyConnectedSpace mL.ker := ‹SimplyConnectedSpace m_L.ker›
    let : LocallyPathConnectedSpace mL.ker := ‹LocallyPathConnectedSpace m_L.ker›
    have hU := isUnitarizableDistinguishedConstituent_iff_linearLevi_of_fixed_product
      (LeviModel := LeviModel) (LeviBorelModel := LeviBorelModel) (LeviCompactModel := LeviCompactModel)
      (E_F := F') (J_F := J') (W_F := W') B K L hsq κ hκ B' K' m' hm' hret' b' k' hb' hk'
      (fun i x ↦ (hBK' i x).1) ℓ' hℓ' (fun i ↦ vectorCharacter_eq_one_of_finite _)
      r' d' q hqs hqcover hqB hqK hsurj' htrace' hBS mL hm_L hret_L ℓ₀ hℓ_L
      (vectorCharacter_eq_one_of_finite _) hlogB b_L k_L hb_L hk_L (fun l ↦ (hBK_L l).1)
      r₀ htrace_L νV
    have hUZ := (splitCentralVectorGroup_normalizedPrincipalSeries_distinguished_and_unitarity_iff
      Z BZ KZ hBZ_top hKZ_bot (m' none) νV).2
    refine hU.trans ⟨fun h ↦ ⟨hUZ.mp (h none), fun i ↦ h (some i)⟩, ?_⟩
    rintro ⟨hz, h⟩ i
    cases i with | none => exact hUZ.mpr hz | some i => exact h i
  · intro X E_KC U AmbientRoot I _ _ _ _ _ _ _ _ _ _ _ _ C hC _ _
      V_A W_A V_H W_H _ _ _ _ _ _ _ _ ambientRootSystem factorRootSystem
      _ _ _ _ ΔH factorRootHom ambientRootHom rootMap hSL₂ hdFactor hreal
      κ hκ hgenκ hirrκ hRot ξ hsξ hξ₀ hξneg hξproj hquarter hκlevel hκend hsq hlift hξconj hclass
    let I' (i : Option J) := i.elim PEmpty I
    let (i : J) : Finite (I' (some i)) := inferInstanceAs (Finite (I i))
    let : IsEmpty (I' none) := inferInstanceAs (IsEmpty PEmpty)
    let : SimplyConnectedSpace (H' none) := inferInstanceAs (SimplyConnectedSpace Z)
    let : LocallyPathConnectedSpace (H' none) := inferInstanceAs (LocallyPathConnectedSpace Z)
    have hdZ : (d' none).toLinearMap.range = Z := Submodule.range_subtype Z
    exact originalLevi_unitarizable_iff_splitCenter_and_full_factors
      (LeviModel := LeviModel) (LeviBorelModel := LeviBorelModel) (LeviCompactModel := LeviCompactModel)
      (E_KC := E_KC) (F' := F') (J' := J') (W' := W') (I' := I')
      C B L θ g hML matrixLevi matrixLeviSmooth matrixLeviInjective jL hg huZi aL a' haLab ha'_L
      hgi hgRange hcen hcentK hM_L hM_H hBS m_L hm_L hret_L b_L k_L hb_L hk_L hBK_L
      m' hm' hret' b' k' hb' hk' hBK' ℓ ℓ' r₀ r' νV d' ambientRootSystem factorRootSystem
      ΔH factorRootHom ambientRootHom rootMap hSL₂ hC hlog' hdFactor hreal
      κ hκ hgenκ hirrκ hRot ξ hsξ hξ₀ hξneg hξproj hquarter hκlevel hκend hBZ_top hKZ_bot rfl Z hdZ
      hsq hlift hξconj hclass hℓ_L hsurj_L htrace_L hℓ' hsurj' htrace'

end Langlands.RealCoveringGroups
