import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviFactorConstituentUnitarity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductCompactSpectrum

/-! # The product criterion for the pullback of a Levi subgroup -/

noncomputable section

open LieAlgebra LieAlgebra.IsKilling LieGroups LieModule Langlands.RootData
open RealCoveringGroup Representation Topology
open scoped Classical ContDiff DirectSum Manifold MonoidAlgebra PiTensorProduct TensorProduct

namespace Langlands.RealCoveringGroups

local notation "VectorChart" E:arg => 𝓘(ℝ, E)
local notation "TangentOf" E:arg G:arg => GroupLieAlgebra (VectorChart E) G

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] tangentFiniteDimensional

local instance originalLeviFullFactor_fdRepReal {M : Type*} [Group M] (V : FDRep ℂ M) : Module ℝ V :=
  Module.restrictScalars ℝ ℂ V

local instance originalLeviFullFactor_fdRepTower {M : Type*} [Group M] (V : FDRep ℂ M) : IsScalarTower ℝ ℂ V :=
  IsScalarTower.restrictScalars ℝ ℂ V

local instance originalLeviFullFactor_fdRepNorm {M : Type*} [Group M] (V : FDRep ℂ M) : NormedAddCommGroup V :=
  NormedAddCommGroup.induced V (Fin (Module.finrank ℂ V) → ℂ)
    (Module.finBasis ℂ V).equivFun.toAddMonoidHom (Module.finBasis ℂ V).equivFun.injective

local instance originalLeviFullFactor_fdRepComplexNorm {M : Type*} [Group M] (V : FDRep ℂ M) : NormedSpace ℂ V :=
  NormedSpace.induced ℂ V (Fin (Module.finrank ℂ V) → ℂ) (Module.finBasis ℂ V).equivFun.toLinearMap

local instance originalLeviFullFactor_fdRepRealNorm {M : Type*} [Group M] (V : FDRep ℂ M) : NormedSpace ℝ V :=
  NormedSpace.induced ℝ V (Fin (Module.finrank ℂ V) → ℂ)
    ((Module.finBasis ℂ V).equivFun.toLinearMap.restrictScalars ℝ)

/-- With all but one factor fixed at the identity, a finite tensor product is
a direct sum of copies of the remaining factor. -/
private theorem externalPiTensorProduct_single_coordinates
    {ι : Type*} [Fintype ι] [DecidableEq ι] {K V : ι → Type*}
    [∀ i, Group (K i)] [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, Module.Finite ℂ (V i)] (ρ : ∀ i, Representation ℂ (K i) (V i)) (i : ι) :
    ∃ (n : ℕ) (e : (⨂[ℂ] j, V j) ≃ₗ[ℂ] (Fin n →₀ V i)),
      ∀ r : K i, ∀ y a, e (externalPiTensorProduct ρ (Pi.mulSingle i r) y) a = ρ i r (e y a) := by
  classical
  let R := ({i}ᶜ : Set ι)
  let e₀ := PiTensorProduct.equivPiTensorComplSingletonTensor ℂ V i
  let e₁ := TensorProduct.equivFinsuppOfBasisLeft (N := V i) (Module.finBasis ℂ (⨂[ℂ] j : R, V j))
  refine ⟨_, e₀.trans e₁, ?_⟩
  intro r y a
  have hr : (fun j : R ↦ Pi.mulSingle (M := K) i r j) = 1 := by
    funext j
    simp only [Pi.mulSingle_eq_of_ne j.property, Pi.one_apply]
  have h := (externalPiTensorProduct_splitFactorEquiv ρ i).toIntertwiningMap.isIntertwining _ _
    (Pi.mulSingle (M := K) i r) y
  change e₀ (externalPiTensorProduct ρ (Pi.mulSingle i r) y) = TensorProduct.map
    (externalPiTensorProduct (fun j : R ↦ ρ j) (fun j : R ↦ Pi.mulSingle (M := K) i r j))
    (ρ i (Pi.mulSingle (M := K) i r i)) (e₀ y) at h
  rw [hr, Pi.mulSingle_eq_same, map_one] at h
  change e₁ (e₀ (externalPiTensorProduct ρ (Pi.mulSingle i r) y)) a = ρ i r (e₁ (e₀ y) a)
  rw [h]
  generalize e₀ y = w
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  | tmul x y => simp only [TensorProduct.map_tmul, Module.End.one_apply, e₁,
      TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, map_smul]

private def intertwiner_source_eq
    {G V W : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {π ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (h : π = ρ) (a : IntertwiningMap ρ σ) : IntertwiningMap π σ :=
  ⟨a.toLinearMap, fun x ↦ by rw [h]; exact a.isIntertwining' x⟩

private theorem externalPiTensorProduct_comp_factors
    {ι : Type*} {G H V : ι → Type*} [∀ i, Group (G i)] [∀ i, Group (H i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (μ : ∀ i, Representation ℂ (G i) (V i)) (f : ∀ i, H i →* G i)
    (δ : ∀ i, Representation ℂ (H i) (V i)) (h : ∀ i, (μ i).comp (f i) = δ i) :
    (externalPiTensorProduct μ).comp (MonoidHom.piMap f) = externalPiTensorProduct δ := by
  change externalPiTensorProduct (fun i ↦ (μ i).comp (f i)) = externalPiTensorProduct δ
  exact congrArg externalPiTensorProduct (funext h)

private theorem originalLevi_contMDiff_of_oneParameter
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group H] [TopologicalSpace H] [ChartedSpace E H] [LieGroup 𝓘(ℝ, E) ∞ H]
    (r : ℝ → H) (hc : Continuous r) (hzero : r 0 = 1)
    (hmul : ∀ s t, r (s + t) = r s * r t) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ r := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : ChartedSpace ℝ (Multiplicative ℝ) := realVectorGroupChartedSpace ℝ
  let : LieGroup 𝓘(ℝ, ℝ) ∞ (Multiplicative ℝ) := realVectorGroupLieGroup ℝ
  let u : Multiplicative ℝ →* H :=
    { toFun := fun t ↦ r t.toAdd
      map_one' := hzero
      map_mul' := fun t v ↦ hmul t.toAdd v.toAdd }
  have hs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (u : Multiplicative ℝ → H) :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom u hc
  exact hs

variable {J G X : Type} [Fintype J] [DecidableEq J]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X]
  (C : AlgebraicDoubleCover G X) (B L : Subgroup G) (θ : MulAut G)
  {H' : Option J → Type} [∀ i, Group (H' i)] [∀ i, TopologicalSpace (H' i)]
  [∀ i, IsTopologicalGroup (H' i)] [∀ i, T2Space (H' i)]
  (g : ∀ i, H' i →* L)

set_option quotPrecheck false in
local notation "leviFactor" => (fun i ↦ L.subtype.comp (g i))
set_option quotPrecheck false in
local notation "K" => cartanFixedSubgroup θ
local notation "D[" i "]" => doubleCoverPullback C (leviFactor i)
local notation "P[" i "]" => doubleCoverPullbackSubgroup C (leviFactor i)
local notation "R[" i "]" => Subgroup.connectedComponentOfOne (doubleCoverPullbackSubgroup C (leviFactor i))
set_option quotPrecheck false in
local notation "s[" i "]" => (D[i]).proj.comp (R[i]).subtype
set_option quotPrecheck false in
local notation "Bᵣ[" i "]" => (B.comap (leviFactor i)).comap (s[i])
set_option quotPrecheck false in
local notation "Kᵣ[" i "]" => ((K).comap (leviFactor i)).comap (s[i])
local notation "Mᵣ[" i "]" => ((Bᵣ[i]) ⊓ (Kᵣ[i]) : Subgroup (R[i]))
set_option quotPrecheck false in
local notation "Bbase[" i "]" => B.comap (leviFactor i)
set_option quotPrecheck false in
local notation "Kbase[" i "]" => (K).comap (leviFactor i)

set_option backward.isDefEq.respectTransparency false in
set_option backward.inferInstanceAs.wrap false in
set_option maxHeartbeats 7900000 in
set_option synthInstance.maxHeartbeats 300000 in
/-- The unitarity criterion on the covering Levi is the conjunction of
the central condition and the criteria on its full simple-factor pullbacks.
The factor indexed by `none` is the split centre. The other factors are
indexed by the simple ideals of the derived Lie algebra.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem originalLevi_unitarizable_iff_splitCenter_and_full_factors
    {LeviModel LeviBorelModel LeviCompactModel E_KC U V AmbientRoot EndA : Type}
    [NormedAddCommGroup LeviModel] [NormedSpace ℝ LeviModel] [CompleteSpace LeviModel] [FiniteDimensional ℝ LeviModel]
    [NormedAddCommGroup LeviBorelModel] [NormedSpace ℝ LeviBorelModel] [FiniteDimensional ℝ LeviBorelModel] [CompleteSpace LeviBorelModel]
    [NormedAddCommGroup LeviCompactModel] [NormedSpace ℝ LeviCompactModel] [FiniteDimensional ℝ LeviCompactModel]
    [NormedAddCommGroup E_KC] [NormedSpace ℝ E_KC] [FiniteDimensional ℝ E_KC]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedSpace ℝ U]
    [IsScalarTower ℝ ℂ U] [Module.Finite ℂ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedRing EndA] [NormedAlgebra ℝ EndA] [CompleteSpace EndA]
    {F' J' W' A' I' : Option J → Type}
    [∀ i, NormedAddCommGroup (F' i)] [∀ i, NormedSpace ℝ (F' i)]
    [∀ i, CompleteSpace (F' i)] [∀ i, FiniteDimensional ℝ (F' i)]
    [∀ i, NormedAddCommGroup (J' i)] [∀ i, NormedSpace ℝ (J' i)]
    [∀ i, FiniteDimensional ℝ (J' i)] [∀ i, CompleteSpace (J' i)]
    [∀ i, NormedAddCommGroup (W' i)] [∀ i, NormedSpace ℝ (W' i)]
    [∀ i, FiniteDimensional ℝ (W' i)]
    [∀ i, NormedAddCommGroup (A' i)] [∀ i, NormedSpace ℝ (A' i)] [∀ i, FiniteDimensional ℝ (A' i)]
    (hML : B ⊓ K ≤ L)
    [ChartedSpace LeviModel L] [LieGroup 𝓘(ℝ, LeviModel) ∞ L]
    [HasCentralRadical ℝ (GroupLieAlgebra 𝓘(ℝ, LeviModel) L)]
    [ChartedSpace LeviBorelModel (B.subgroupOf L)] [LieGroup 𝓘(ℝ, LeviBorelModel) ∞ (B.subgroupOf L)]
    [ChartedSpace LeviCompactModel ((K).subgroupOf L)] [LieGroup 𝓘(ℝ, LeviCompactModel) ∞ ((K).subgroupOf L)]
    [CompactSpace ((K).subgroupOf L)] [Finite ↥(B.subgroupOf L ⊓ (K).subgroupOf L)]
    [ChartedSpace E_KC (C.preimage K)] [LieGroup 𝓘(ℝ, E_KC) ∞ (C.preimage K)]
    [∀ i, ChartedSpace (F' i) (H' i)] [∀ i, LieGroup 𝓘(ℝ, F' i) ∞ (H' i)]
    [∀ i, ChartedSpace (J' i) (Bbase[i])] [∀ i, LieGroup 𝓘(ℝ, J' i) ∞ (Bbase[i])]
    [∀ i, ChartedSpace (W' i) (Kbase[i])] [∀ i, LieGroup 𝓘(ℝ, W' i) ∞ (Kbase[i])]
    [∀ i, CompactSpace (Kbase[i])] [∀ i, Finite ↥(Bbase[i] ⊓ Kbase[i])]
    [∀ i, DiscreteTopology ↥(Bbase[i] ⊓ Kbase[i])]
    [∀ i, ConnectedSpace (H' i)] [∀ i, Finite (g i).ker]
    [SimplyConnectedSpace (H' none)] [LocallyPathConnectedSpace (H' none)] [IsMulTorsionFree (H' none)]
    (matrixLevi : L →* EndAˣ) (matrixLeviSmooth : ContMDiff 𝓘(ℝ, LeviModel) 𝓘(ℝ, EndA) ∞ matrixLevi)
    (matrixLeviInjective : Function.Injective matrixLevi)
    (jL : J ≃ {I' : LieIdeal ℝ (derivedSeries ℝ (GroupLieAlgebra 𝓘(ℝ, LeviModel) L) 1) // IsAtom I'})
    (hg : ∀ i, ContMDiff 𝓘(ℝ, F' i) 𝓘(ℝ, LeviModel) ∞ (g i))
    (huZi : Function.Injective (g none))
    (aL : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, LeviModel) L)) [aL.IsCartanSubalgebra]
    (a' : ∀ i, LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, F' i) (H' i)))
    [∀ i, (a' i).IsCartanSubalgebra]
    (haLab : ∀ X ∈ aL, ∀ Y ∈ aL, ⁅X, Y⁆ = 0)
    (ha'_L : ∀ i, a' i ≤ aL.comap (homLieHom (g i) (hg i)))
    (hgi : ∀ i, Function.Injective (homLieHom (g i) (hg i)))
    (hgRange : ∀ i, (homLieHom (g i) (hg i)).toLinearMap.range =
      i.elim (center ℝ (GroupLieAlgebra 𝓘(ℝ, LeviModel) L)).toSubmodule
        (fun k ↦ (jL k).val.toSubmodule.map
          (derivedSeries ℝ (GroupLieAlgebra 𝓘(ℝ, LeviModel) L) 1).incl.toLinearMap))
    (hcen : ∀ i : J, Finite (Subgroup.center (H' (some i))))
    (hcentK : ∀ i : J, Subgroup.center (H' (some i)) ≤ Kbase[some i])
    (hM_L : B.subgroupOf L ⊓ (K).subgroupOf L = Subgroup.centralizer
      (exponentialSubgroup (M := 𝓘(ℝ, LeviModel)) aL.toSubmodule : Set L) ⊓ (K).subgroupOf L)
    (hM_H : ∀ i : J, Bbase[some i] ⊓ Kbase[some i] = Subgroup.centralizer
      (exponentialSubgroup (M := 𝓘(ℝ, F' (some i))) (a' (some i)).toSubmodule :
        Set (H' (some i))) ⊓ Kbase[some i])
    (hBS : ∀ g : L, ∃ b : B.subgroupOf L,
      ∃ s : Subgroup.connectedComponentOfOne L, (b : L) * (s : L) = g)
    (m_L : B.subgroupOf L →* ↥(B.subgroupOf L ⊓ (K).subgroupOf L))
    [SimplyConnectedSpace m_L.ker] [LocallyPathConnectedSpace m_L.ker]
    (hm_L : Continuous m_L) (hret_L : ∀ z, m_L (Subgroup.inclusion inf_le_left z) = z)
    (b_L : L → B.subgroupOf L) (k_L : L → (K).subgroupOf L)
    (hb_L : ContMDiff 𝓘(ℝ, LeviModel) 𝓘(ℝ, LeviBorelModel) ∞ b_L)
    (hk_L : ContMDiff 𝓘(ℝ, LeviModel) 𝓘(ℝ, LeviCompactModel) ∞ k_L)
    (hBK_L : ∀ g : L, (b_L g : L) * (k_L g : L) = g ∧ m_L (b_L g) = 1)
    (m' : ∀ i, Bbase[i] →* ↥(Bbase[i] ⊓ Kbase[i]))
    [∀ i, SimplyConnectedSpace (m' i).ker] [∀ i, LocallyPathConnectedSpace (m' i).ker]
    (hm' : ∀ i, Continuous (m' i))
    (hret' : ∀ i x, m' i (Subgroup.inclusion inf_le_left x) = x)
    (b' : ∀ i, H' i → Bbase[i]) (k' : ∀ i, H' i → Kbase[i])
    (hb' : ∀ i, ContMDiff 𝓘(ℝ, F' i) 𝓘(ℝ, J' i) ∞ (b' i))
    (hk' : ∀ i, ContMDiff 𝓘(ℝ, F' i) 𝓘(ℝ, W' i) ∞ (k' i))
    (hBK' : ∀ i (x : H' i), (b' i x : H' i) * (k' i x : H' i) = x ∧ m' i (b' i x) = 1)
    (ambientLog : B →* Multiplicative V) (ℓ' : ∀ i, B.comap (leviFactor i) →* Multiplicative (A' i))
    (r₀ : Finset (V →ₗ[ℝ] ℝ)) (r' : ∀ i, Finset (A' i →ₗ[ℝ] ℝ))
    (νV : V →ₗ[ℝ] ℂ) (d' : ∀ i, A' i →L[ℝ] V)
    {V_A W_A : Type} {V_H W_H : J → Type}
    [AddCommGroup V_A] [Module ℝ V_A]
    [AddCommGroup W_A] [Module ℝ W_A]
    [∀ i, AddCommGroup (V_H i)] [∀ i, Module ℝ (V_H i)]
    [∀ i, AddCommGroup (W_H i)] [∀ i, Module ℝ (W_H i)]
    (ambientRootSystem : RootPairing AmbientRoot ℝ V_A W_A)
    (factorRootSystem : ∀ i : J, RootPairing (I' (some i)) ℝ (V_H i) (W_H i))
    [∀ i : J, Finite (I' (some i))]
    [∀ i, (factorRootSystem i).IsCrystallographic] [∀ i, (factorRootSystem i).IsReduced] [∀ i, (factorRootSystem i).IsRootSystem]
    [IsEmpty (I' none)]
    (ΔH : ∀ i, (factorRootSystem i).Base)
    (factorRootHom : ∀ i : J, I' (some i) → RealSL 2 →* H' (some i))
    (ambientRootHom : AmbientRoot → RealSL 2 →* G)
    (rootMap : ∀ i, (ΔH i).support → AmbientRoot)
    (hSL₂ : ∀ i (a : (ΔH i).support), (leviFactor (some i)).comp (factorRootHom i a) = ambientRootHom (rootMap i a))
    (hC : IsTopologicalDoubleCover C)
    (hlog' : ∀ i (b : B.comap (leviFactor i)), d' i (ℓ' i b).toAdd = (ambientLog ((leviFactor i).subgroupComap B b)).toAdd)
    (hdFactor : ∀ i : J, Function.Injective (d' (some i)))
    (hreal : ∀ (i : J) (x : A' (some i)), (νV (d' (some i) x)).im = 0)
    (κ : Representation ℂ (C.preimage K) U)
    (hκ : letI := complexModuleReal U; letI := complexModuleScalarTower U
      IsSmoothFiniteRepresentation (I := 𝓘(ℝ, E_KC)) inferInstance κ)
    (hgenκ : (preimageCover C K).IsGenuine κ)
    (hirrκ : IsIrreducible (κ.comp ((C.preimage B).comap (C.preimage K).subtype).subtype))
    (hRot : ∀ i : J,
      ∃ (γ : I' (some i) → ℝ → Kᵣ[some i])
        (endR : I' (some i) → ↥(Mᵣ[some i])),
        (∀ a, Continuous (γ a)) ∧
        (∀ a, γ a 0 = 1) ∧
        (∀ a s t, γ a (s + t) = γ a s * γ a t) ∧
        (∀ a, γ a (4 * Real.pi) = 1) ∧
        Subgroup.closure (Set.range fun z : I' (some i) × ℝ ↦ γ z.1 z.2) = ⊤ ∧
        (∀ a t, s[some i] (γ a t) = factorRootHom i a (sl2Rotation t)) ∧
        (∀ a, Subgroup.inclusion (show Mᵣ[some i] ≤ Kᵣ[some i] from inf_le_right)
          (endR a) = γ a Real.pi) ∧
        (∀ a b, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ t : ℝ,
          γ b (Real.pi / 2) * γ a t * (γ b (Real.pi / 2))⁻¹ =
            γ ((factorRootSystem i).reflectionPerm b a) (ε * t)) ∧
        Subgroup.closure (Set.range fun a ↦ factorRootHom i a (-1)) = Bbase[some i] ⊓ Kbase[some i])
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
    (hBZ_top : Bbase[none] = ⊤) (hKZ_bot : Kbase[none] = ⊥) (hrZ : r' none = ∅)
    (Z : Submodule ℝ V) (hdZ : (d' none).toLinearMap.range = Z)
    (hsq : ∀ (i : J) (x : ↥(B.comap (leviFactor (some i)) ⊓ (K).comap (leviFactor (some i)))), x ^ 2 = 1)
    (hlift : ∀ (i : J) (x : C.preimage (B ⊓ K)), ∃ a : H' (some i) ≃ₜ* H' (some i), ∀ y,
      leviFactor (some i) (a y) = C.proj (x : X) * leviFactor (some i) y * (C.proj (x : X))⁻¹)
    (hξconj : ∀ (x : C.preimage (B ⊓ K)) j,
      (∀ t, (C.proj (x : X))⁻¹ * C.proj (ξ j t) * C.proj (x : X) = C.proj (ξ j t)) ∨
        (∀ t, (C.proj (x : X))⁻¹ * C.proj (ξ j t) * C.proj (x : X) = C.proj (ξ j (-t))))
    (hclass : ∀ i : J, ConnectedSpace (P[some i]) ∨
      ∃ s : H' (some i) →* P[some i], Continuous s ∧ (D[some i]).proj.comp s = MonoidHom.id _)
    (hℓ_L : ContMDiff 𝓘(ℝ, LeviBorelModel) 𝓘(ℝ, V) ∞
      (fun x : B.subgroupOf L ↦ (ambientLog (L.subtype.subgroupComap B x)).toAdd))
    (hsurj_L : Function.Surjective (mfderiv 𝓘(ℝ, LeviBorelModel) 𝓘(ℝ, V)
      (fun x : B.subgroupOf L ↦ (ambientLog (L.subtype.subgroupComap B x)).toAdd) 1))
    (htrace_L : ∀ x : GroupLieAlgebra 𝓘(ℝ, LeviBorelModel) (B.subgroupOf L), (∑ α ∈ r₀, α)
      (mfderiv 𝓘(ℝ, LeviBorelModel) 𝓘(ℝ, V) (fun y : B.subgroupOf L ↦ (ambientLog (L.subtype.subgroupComap B y)).toAdd) 1 x)
        = LinearMap.trace ℝ _ (LieAlgebra.ad ℝ _ x))
    (hℓ' : ∀ i, ContMDiff 𝓘(ℝ, J' i) 𝓘(ℝ, A' i) ∞ (fun b : Bbase[i] ↦ (ℓ' i b).toAdd))
    (hsurj' : ∀ i, Function.Surjective (mfderiv 𝓘(ℝ, J' i) 𝓘(ℝ, A' i) (fun b : Bbase[i] ↦ (ℓ' i b).toAdd) 1))
    (htrace' : ∀ i (x : GroupLieAlgebra 𝓘(ℝ, J' i) (Bbase[i])), (∑ α ∈ r' i, α)
      (mfderiv 𝓘(ℝ, J' i) 𝓘(ℝ, A' i) (fun b : Bbase[i] ↦ (ℓ' i b).toAdd) 1 x) =
        LinearMap.trace ℝ _ (LieAlgebra.ad ℝ _ x)) :
    OriginalLeviEquation82b C B L θ (fun i : J ↦ g (some i))
      (E_L := LeviModel) (F := fun i ↦ F' (some i)) (EK := fun i ↦ W' (some i))
      hC (fun i ↦ continuous_subtype_val.comp (hg (some i)).continuous)
      m_L (fun i ↦ m' (some i)) ambientLog (fun i ↦ ℓ' (some i)) r₀ (fun i ↦ r' (some i))
      νV Z (fun i ↦ d' (some i)) κ (fun i a t ↦ factorRootHom i a (sl2Rotation t)) := by
  classical
  let B' (i : Option J) := B.comap (L.subtype.comp (g i))
  let K' (i : Option J) := (K).comap (L.subtype.comp (g i))
  let qB : B.subgroupOf L →* B := L.subtype.subgroupComap B
  have hcξ (a : AmbientRoot) := (hsξ a).continuous
  unfold OriginalLeviEquation82b
  let G₀ := C.preimage L
  let projectionLevi : G₀ →* L := C.proj.subgroupComap L
  let hLeviCover := preimage_proj_isCoveringMap C L hC
  let B₀ := (preimageCover C L).preimage (B.subgroupOf L)
  let K₀ := (preimageCover C L).preimage ((K).subgroupOf L)
  let S₀ := Subgroup.connectedComponentOfOne G₀
  let cG₀ : ChartedSpace LeviModel G₀ := localHomeomorphPullbackChartedSpace hLeviCover.isLocalHomeomorph
  let cB₀ : ChartedSpace LeviBorelModel B₀ := localHomeomorphPullbackChartedSpace
    (hLeviCover.restrictPreimage (B.subgroupOf L : Set L)).isLocalHomeomorph
  let cK₀ : ChartedSpace LeviCompactModel K₀ := localHomeomorphPullbackChartedSpace
    (hLeviCover.restrictPreimage ((K).subgroupOf L : Set L)).isLocalHomeomorph
  let factorMap (i : Option J) := L.subtype.comp (g i)
  let factorCover (i : Option J) := doubleCoverPullback C (factorMap i)
  let factorFull (i : Option J) := doubleCoverPullbackSubgroup C (factorMap i)
  let factorConn (i : Option J) := Subgroup.connectedComponentOfOne (factorFull i)
  let factorProjection (i : Option J) := (factorCover i).proj.comp (factorConn i).subtype
  let borelConn (i : Option J) := (B' i).comap (factorProjection i)
  let compactConn (i : Option J) := (K' i).comap (factorProjection i)
  let cartanConn (i : Option J) := borelConn i ⊓ compactConn i
  let borelFull (i : Option J) := (factorCover i).preimage (B' i)
  let compactFull (i : Option J) := (factorCover i).preimage (K' i)
  let cartanFull (i : Option J) := borelFull i ⊓ compactFull i
  let k₀A : K₀ →* C.preimage K := G₀.subtype.subgroupComap (C.preimage K)
  let i₀A : ↥(C.preimage (B ⊓ K)) →* C.preimage K :=
    Subgroup.inclusion (Subgroup.comap_mono inf_le_right)
  let jF (i : J) : ↥(cartanFull (some i)) →* C.preimage (B ⊓ K) :=
    doubleCoverPullbackPreimageToAmbient C (factorMap (some i)) (B ⊓ K)
  let kRA (i : Option J) : compactConn i →* C.preimage K :=
    (doubleCoverPullbackPreimageToAmbient C (factorMap i) K).comp
      ((factorConn i).subtype.subgroupComap (compactFull i))
  let ρ := κ.comp i₀A
  let κ₀ : Representation ℂ K₀ U := κ.comp k₀A
  let ρ₀ : Representation ℂ ↥(B₀ ⊓ K₀) U := κ₀.comp (Subgroup.inclusion (show B₀ ⊓ K₀ ≤ K₀ from inf_le_right))
  let ℓ₀ : B₀ →* Multiplicative V := ambientLog.comp ((C.proj.comp G₀.subtype).subgroupComap B)
  let ℓConn (i : Option J) : borelConn i →* Multiplicative (A' i) :=
    (ℓ' i).comp ((factorProjection i).subgroupComap (B' i))
  let ℓF (i : J) : borelFull (some i) →* Multiplicative (A' (some i)) :=
    (ℓ' (some i)).comp ((factorCover (some i)).proj.subgroupComap (B' (some i)))
  let : ChartedSpace LeviModel G₀ := cG₀
  let : ChartedSpace LeviBorelModel B₀ := cB₀
  let : ChartedSpace LeviCompactModel K₀ := cK₀
  let : Finite projectionLevi.ker := proj_ker_finite (preimageCover C L)
  let : DiscreteTopology ↥(B.subgroupOf L ⊓ (K).subgroupOf L) := Finite.instDiscreteTopology
  have hInducing := exists_leviFactor_inducing_data_of_covering
    (G := ↥L) (E := ↥G₀) (F := LeviModel) (J := LeviBorelModel) (T := LeviCompactModel)
    projectionLevi hLeviCover (preimage_proj_surjective C L)
    (B.subgroupOf L) ((K).subgroupOf L) m_L hm_L hret_L b_L k_L hb_L hk_L hBK_L
  dsimp only at hInducing
  obtain ⟨lG₀, lB₀, lK₀, hcompact₀, hdiscrete₀, m₀, b₀, k₀, hm₀, hret₀, hproj₀,
    hsimply₀, hpath₀, hb₀, hk₀, hBK₀⟩ := hInducing
  let : LieGroup 𝓘(ℝ, LeviModel) ∞ G₀ := lG₀
  let : LieGroup 𝓘(ℝ, LeviBorelModel) ∞ B₀ := lB₀
  let : LieGroup 𝓘(ℝ, LeviCompactModel) ∞ K₀ := lK₀
  let : ChartedSpace LeviCompactModel ↥((C.preimage K).comap (C.preimage L).subtype) := cK₀
  let : LieGroup 𝓘(ℝ, LeviCompactModel) ∞ ↥((C.preimage K).comap (C.preimage L).subtype) := lK₀
  let : CompactSpace K₀ := hcompact₀
  let : Finite ↥(B₀ ⊓ K₀) := finite_comap_of_finite_ker projectionLevi (B.subgroupOf L ⊓ (K).subgroupOf L)
  let := hsimply₀
  let := hpath₀
  let : DiscreteTopology ↥(B₀ ⊓ K₀) := hdiscrete₀
  have hfin : ∀ (i : Option J), i ≠ none → Finite (Subgroup.center (H' i)) :=
    Option.rec (fun hi ↦ (hi rfl).elim) (fun i _ ↦ hcen i)
  have hcent : ∀ (i : Option J), i ≠ none → Subgroup.center (H' i) ≤ (K' i) :=
    Option.rec (fun hi ↦ (hi rfl).elim) (fun i _ ↦ hcentK i)
  have hMH (i : Option J) : (B' i) ⊓ (K' i) = Subgroup.centralizer
      (exponentialSubgroup (M := 𝓘(ℝ, F' i)) (a' i).toSubmodule : Set (H' i)) ⊓ (K' i) := by
    cases i with
    | none =>
      have hb : K' none = ⊥ := hKZ_bot
      rw [hb, inf_bot_eq, inf_bot_eq]
    | some i => exact hM_H i
  let (i : Option J) : ConnectedSpace (m' i).ker := by
    let : SimplyConnectedSpace (m' i).ker := inferInstance
    infer_instance
  let product := Classical.choice <|
    exists_originalLeviCoveringProduct (E := LeviModel) (F := F') (H := H') C hC B K L matrixLevi matrixLeviSmooth matrixLeviInjective jL g hg huZi aL a' haLab ha'_L
      m_L hm_L hret_L m' b' k' hBK' hfin hcent hM_L hMH hgi hgRange
  let qB₀ : B₀ →* B.subgroupOf L := projectionLevi.subgroupComap (B.subgroupOf L)
  have hqB₀ : IsLocalDiffeomorph (VectorChart LeviBorelModel) (VectorChart LeviBorelModel) ∞ (qB₀ : B₀ → B.subgroupOf L) :=
    localHomeomorphPullback_isLocalDiffeomorph
      (hLeviCover.restrictPreimage (B.subgroupOf L : Set L)).isLocalHomeomorph
  let ℓLinear : B.subgroupOf L →* Multiplicative V := ambientLog.comp qB
  have hlogComp : ℓ₀ = ℓLinear.comp qB₀ := MonoidHom.ext fun _ ↦ rfl
  have hℓ₀ : ContMDiff (VectorChart LeviBorelModel) (VectorChart V) ∞ (fun x : B₀ ↦ (ℓ₀ x).toAdd) := by
    rw [hlogComp]
    exact hℓ_L.comp hqB₀.contMDiff
  have htrace (Y : TangentOf LeviBorelModel B₀) :
      (∑ α ∈ r₀, α) (mfderiv (VectorChart LeviBorelModel) (VectorChart V) (fun y : B₀ ↦ (ℓ₀ y).toAdd) 1 Y) =
        LinearMap.trace ℝ (TangentOf LeviBorelModel B₀) (LieAlgebra.ad ℝ (TangentOf LeviBorelModel B₀) Y) := by
    rw [hlogComp]
    exact (vectorCharacter_logarithm_normalization_of_localDiffeomorph qB₀ hqB₀
      ℓLinear r₀ hℓ_L hsurj_L htrace_L).2 Y
  let Mκ := (C.preimage B).comap (C.preimage K).subtype
  let ρK : Representation ℂ Mκ U := κ.comp Mκ.subtype
  let : IsSimpleModule ℂ[Mκ] ρK.asModule :=
    (irreducible_iff_isSimpleModule_asModule ρK).mp hirrκ
  let : Nontrivial ρK.asModule := IsSimpleModule.nontrivial ℂ[Mκ] ρK.asModule
  let : Nontrivial U := ρK.asModuleEquiv.symm.toEquiv.nontrivial
  have hexists : ∃ T : ∀ i, Subrepresentation (ρ.comp (jF i)), ∀ i, IsIrreducible (T i).toRepresentation := by
    have hT (i : J) := exists_irreducible_subrepresentation_of_finite (ρ.comp (jF i))
    choose T hσ using hT
    exact ⟨T, hσ⟩
  refine ⟨hreal, m₀, hm₀, hret₀, hproj₀, hexists, ?_⟩
  intro T hσ
  let σ (i : J) := (T i).toRepresentation
  have hσemb (i : J) : ∃ e : IntertwiningMap (σ i) (ρ.comp (jF i)), Function.Injective e := by
    let e : IntertwiningMap (σ i) (ρ.comp (jF i)) :=
      ⟨(T i).toSubmodule.subtype, fun _ ↦ by ext; rfl⟩
    exact ⟨e, Subtype.val_injective⟩
  have hBZ : (borelConn none) = ⊤ := by
    change (B' none).comap (factorProjection none) = ⊤
    have hb : B' none = ⊤ := hBZ_top
    rw [hb, Subgroup.comap_top]
  have hKZ : (compactConn none) = ⊥ := by
    change (K' none).comap (factorProjection none) = ⊥
    have hk : K' none = ⊥ := hKZ_bot
    rw [hk, MonoidHom.comap_bot]
    exact MonoidHom.ker_eq_bot _ product.center_projection_bijective.1
  choose γ_H end_H hc_H hzero_H hmul_H hper_H hgen_H hγproj hhalf_H hquarter_H hEndGen_H using hRot
  let rotation : ∀ (i : Option J), I' i → ℝ → (compactConn i) :=
    Option.rec (fun a ↦ isEmptyElim a) γ_H
  let endR : ∀ (i : Option J), I' i → ↥(cartanConn i) :=
    Option.rec (fun a ↦ isEmptyElim a) end_H
  have hcγ : ∀ (i : Option J) (a : I' i), Continuous (rotation i a) :=
    Option.rec isEmptyElim hc_H
  have hγ₀ : ∀ (i : Option J) (a : I' i), rotation i a 0 = 1 :=
    Option.rec isEmptyElim hzero_H
  have hγmul : ∀ (i : Option J) (a : I' i) (s t : ℝ), rotation i a (s + t) = rotation i a s * rotation i a t :=
    Option.rec (fun a s t ↦ isEmptyElim a) hmul_H
  have hγper : ∀ (i : Option J) (a : I' i), rotation i a (4 * Real.pi) = 1 :=
    Option.rec isEmptyElim hper_H
  have hγgen (i : Option J) : Subgroup.closure (Set.range fun z : I' i × ℝ ↦ rotation i z.1 z.2) = ⊤ := by
    cases i with
    | none =>
      apply top_unique
      intro x _
      have hx : x = 1 := Subtype.ext (Subgroup.mem_bot.mp (hKZ ▸ x.property))
      rw [hx]
      exact Subgroup.one_mem _
    | some i => exact hgen_H i
  have hend : ∀ (i : Option J) (a : I' i), Subgroup.inclusion (show (cartanConn i) ≤ (compactConn i) from inf_le_right) (endR i a) = rotation i a Real.pi :=
    Option.rec isEmptyElim hhalf_H
  have hgenEnd (i : J) (hinj : Function.Injective (factorProjection (some i))) :
      Subgroup.closure (Set.range (endR (some i))) = ⊤ := by
    let q := (factorProjection (some i)).comp (cartanConn (some i)).subtype
    have hqi : Function.Injective q := hinj.comp (cartanConn (some i)).subtype_injective
    have hq (a : I' (some i)) : q (endR (some i) a) = factorRootHom i a (-1) := by
      change (factorProjection (some i)) ((endR (some i) a : (cartanConn (some i))) : (factorConn (some i))) = _
      have ha := congrArg (fun x : (compactConn (some i)) ↦ (factorProjection (some i)) (x : (factorConn (some i)))) (hend (some i) a)
      exact ha.trans ((hγproj i a Real.pi).trans (congrArg (factorRootHom i a) sl2Rotation_pi))
    have hmapped : (Subgroup.closure (Set.range (endR (some i)))).map q =
        (B' (some i)) ⊓ (K' (some i)) := by
      rw [MonoidHom.map_closure, ← Set.range_comp]
      exact (congrArg (fun ff : I' (some i) → H' (some i) ↦ Subgroup.closure (Set.range ff))
        (funext hq)).trans (hEndGen_H i)
    apply top_unique
    intro x _
    have hx : q x ∈ (B' (some i)) ⊓ (K' (some i)) := x.property
    rw [← hmapped] at hx
    obtain ⟨y, hy, h⟩ := Subgroup.mem_map.mp hx
    exact hqi h ▸ hy
  let (i : Option J) : Finite (factorProjection i).ker := product.projection_finite_kernel i
  let (i : J) : Finite (factorCover (some i)).proj.ker := proj_ker_finite (factorCover (some i))
  have liftedR (i : Option J) :=
    exists_leviFactor_inducing_data_of_covering (F := F' i) (J := J' i) (T := W' i)
      (factorProjection i) (product.projection_covering i) (product.projection_surjective i)
      (B' i) (K' i) (m' i) (hm' i) (hret' i) (b' i) (k' i) (hb' i) (hk' i) (hBK' i)
  have liftedF (i : J) :=
    exists_leviFactor_inducing_data_of_covering (F := F' (some i)) (J := J' (some i)) (T := W' (some i))
      (factorCover (some i)).proj (product.full_projection_covering i) (factorCover (some i)).surjective
      (B' (some i)) (K' (some i)) (m' (some i)) (hm' (some i)) (hret' (some i))
      (b' (some i)) (k' (some i)) (hb' (some i)) (hk' (some i)) (hBK' (some i))
  let (i : Option J) : ChartedSpace (F' i) (factorConn i) :=
    localHomeomorphPullbackChartedSpace (V := F' i) (product.projection_covering i).isLocalHomeomorph
  let (i : Option J) : ChartedSpace (J' i) (borelConn i) :=
    localHomeomorphPullbackChartedSpace (V := J' i)
      ((product.projection_covering i).restrictPreimage ((B' i) : Set (H' i))).isLocalHomeomorph
  let (i : Option J) : ChartedSpace (W' i) (compactConn i) :=
    localHomeomorphPullbackChartedSpace (V := W' i)
      ((product.projection_covering i).restrictPreimage ((K' i) : Set (H' i))).isLocalHomeomorph
  let (i : Option J) : LieGroup 𝓘(ℝ, F' i) ∞ (factorConn i) := (liftedR i).1
  let (i : Option J) : LieGroup 𝓘(ℝ, J' i) ∞ (borelConn i) := (liftedR i).2.1
  let (i : Option J) : LieGroup 𝓘(ℝ, W' i) ∞ (compactConn i) := (liftedR i).2.2.1
  let (i : Option J) : CompactSpace (compactConn i) := (liftedR i).2.2.2.1
  let (i : Option J) : Finite ↥(cartanConn i) :=
    finite_comap_of_finite_ker (factorProjection i) (B' i ⊓ K' i)
  let qConn (i : Option J) : borelConn i →* B' i := (factorProjection i).subgroupComap (B' i)
  have hqB (i : Option J) : IsLocalDiffeomorph (VectorChart (J' i)) (VectorChart (J' i)) ∞
      (qConn i : borelConn i → B' i) :=
    localHomeomorphPullback_isLocalDiffeomorph
      ((product.projection_covering i).restrictPreimage ((B' i) : Set (H' i))).isLocalHomeomorph
  choose m bR kR hm hretR₀ _ hsimplyR _ hbR hkR hBKR using
    (fun i : Option J ↦ (liftedR i).2.2.2.2.2)
  have hretR (i : Option J) :
      (m i).comp (Subgroup.inclusion inf_le_left) = MonoidHom.id (cartanConn i) :=
    MonoidHom.ext (hretR₀ i)
  let (i : Option J) : ConnectedSpace (m i).ker := by
    let : SimplyConnectedSpace (m i).ker := hsimplyR i
    infer_instance
  let (i : J) : ChartedSpace (F' (some i)) (factorFull (some i)) :=
    localHomeomorphPullbackChartedSpace (V := F' (some i))
      (product.full_projection_covering i).isLocalHomeomorph
  let cBF (i : J) : ChartedSpace (J' (some i)) (borelFull (some i)) :=
    localHomeomorphPullbackChartedSpace (V := J' (some i))
      ((product.full_projection_covering i).restrictPreimage ((B' (some i)) : Set (H' (some i)))).isLocalHomeomorph
  letI := cBF
  let (i : J) : ChartedSpace (J' (some i)) ↥((B' (some i)).comap (factorCover (some i)).proj) :=
    cBF i
  let (i : J) : ChartedSpace (W' (some i)) (compactFull (some i)) :=
    localHomeomorphPullbackChartedSpace (V := W' (some i))
      ((product.full_projection_covering i).restrictPreimage ((K' (some i)) : Set (H' (some i)))).isLocalHomeomorph
  let (i : J) : LieGroup 𝓘(ℝ, F' (some i)) ∞ (factorFull (some i)) := (liftedF i).1
  let (i : J) : LieGroup 𝓘(ℝ, J' (some i)) ∞ (borelFull (some i)) := (liftedF i).2.1
  let (i : J) : LieGroup 𝓘(ℝ, W' (some i)) ∞ (compactFull (some i)) := (liftedF i).2.2.1
  let (i : J) : CompactSpace (compactFull (some i)) := (liftedF i).2.2.2.1
  let finiteF (i : J) : Finite ↥(cartanFull (some i)) :=
    finite_comap_of_finite_ker (factorCover (some i)).proj (B' (some i) ⊓ K' (some i))
  letI := finiteF
  let (i : J) : Finite ↥((factorCover (some i)).preimage ((B' (some i)) ⊓ (K' (some i)))) :=
    finiteF i
  let qFull (i : J) : borelFull (some i) →* B' (some i) :=
    (factorCover (some i)).proj.subgroupComap (B' (some i))
  have hqBF (i : J) : IsLocalDiffeomorph (VectorChart (J' (some i))) (VectorChart (J' (some i))) ∞
      (qFull i : borelFull (some i) → B' (some i)) :=
    localHomeomorphPullback_isLocalDiffeomorph
      ((product.full_projection_covering i).restrictPreimage ((B' (some i)) : Set (H' (some i)))).isLocalHomeomorph
  choose mF bF kF hmF hretF₀ hprojF hsimplyF _ hbF hkF hBKF using
    (fun i : J ↦ (liftedF i).2.2.2.2.2)
  have hretF (i : J) :
      (mF i).comp (Subgroup.inclusion inf_le_left) = MonoidHom.id (cartanFull (some i)) :=
    MonoidHom.ext (hretF₀ i)
  let hConnF (i : J) : ConnectedSpace (mF i).ker := by
    let : SimplyConnectedSpace (mF i).ker := hsimplyF i
    infer_instance
  letI := hConnF
  have hsγ (i : Option J) (a : I' i) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, W' i) ∞ (rotation i a) :=
    originalLevi_contMDiff_of_oneParameter (rotation i a) (hcγ i a) (hγ₀ i a) (hγmul i a)
  let p := product.multiply
  let u := product.coordinate
  have hp := product.surjective
  have hcover := product.covering
  have hu := product.coordinate_to_total
  have hcomm := product.commute
  have hprod := product.multiply_eq
  have hB := product.borel_preimage
  have hK := product.compact_preimage
  let : Fact (IsOpen (S₀ : Set G₀)) := ⟨product.open_component⟩
  let : LocallyPathConnectedSpace L := product.base_levi_locallyPathConnected
  have hBS : ∀ g : G₀, ∃ b : B₀, ∃ s : S₀, (b : G₀) * (s : G₀) = g :=
    exists_borelPreimage_mul_identityComponent_of_coveringMap
      (C.proj.subgroupComap L) product.levi_covering (B.subgroupOf L) hBS
  let : CompleteSpace LeviCompactModel := FiniteDimensional.complete ℝ LeviCompactModel
  let : CompleteSpace E_KC := FiniteDimensional.complete ℝ E_KC
  have hK₀ : ContMDiff 𝓘(ℝ, LeviCompactModel) 𝓘(ℝ, LeviModel) ∞ (K₀).subtype :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom (K₀).subtype continuous_subtype_val
  have hK_A : ContMDiff 𝓘(ℝ, LeviCompactModel) 𝓘(ℝ, E_KC) ∞ (fun x : K₀ ↦ k₀A x) :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom (k₀A)
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
  let pK := factorProductSubgroupMap S₀ K₀ p (compactConn) hK
  have hκ' : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, LeviCompactModel)) inferInstance κ₀ := by
    let : Module ℝ U := complexModuleReal U
    let : IsScalarTower ℝ ℂ U := complexModuleScalarTower U
    exact smoothFiniteRepresentation_change_realScalars inferInstance κ₀ (hκ.comp k₀A hK_A)
  let : Module ℝ U := complexModuleReal U
  let : IsScalarTower ℝ ℂ U := complexModuleScalarTower U
  have hκ₀ := hκ.comp k₀A hK_A
  have hℓ (i : Option J) : ContMDiff 𝓘(ℝ, J' i) 𝓘(ℝ, A' i) ∞
      (fun b : (borelConn i) ↦ (ℓConn i b).toAdd) :=
    (hℓ' i).comp (hqB i).contMDiff
  have hℓF (i : J) : ContMDiff 𝓘(ℝ, J' (some i)) 𝓘(ℝ, A' (some i)) ∞
      (fun b : (borelFull (some i)) ↦ (ℓF i b).toAdd) :=
    (hℓ' (some i)).comp (hqBF i).contMDiff
  have hnorm (i : Option J) := vectorCharacter_logarithm_normalization_of_localDiffeomorph
    ((factorProjection i).subgroupComap (B' i)) (hqB i)
    (ℓ' i) (r' i) (hℓ' i) (hsurj' i) (htrace' i)
  have hℓR (i : Option J) :
      (ℓConn i).comp (Subgroup.inclusion (show (cartanConn i) ≤ (borelConn i) from inf_le_left)) = 1 :=
    vectorCharacter_eq_one_of_finite _
  have hℓM : ℓ₀.comp (Subgroup.inclusion (show B₀ ⊓ K₀ ≤ B₀ from inf_le_left)) = 1 :=
    vectorCharacter_eq_one_of_finite _
  let eA : C.preimage (B ⊓ K) →* ↥((C.preimage B).comap (C.preimage K).subtype) :=
    (i₀A).codRestrict _ (fun x ↦ x.property.1)
  have heA : Function.Surjective eA := fun x ↦ ⟨⟨x.val.val, x.property, x.val.property⟩, Subtype.ext rfl⟩
  have hirrρ : IsIrreducible ρ :=
    (irreducible_comp_surjective_iff eA heA _).mpr hirrκ
  have hzρ : ρ (preimageCover C (B ⊓ K)).z = -1 := by
    apply LinearMap.ext
    intro x
    change κ (i₀A (preimageCover C (B ⊓ K)).z) x = -x
    rw [show i₀A (preimageCover C (B ⊓ K)).z = (preimageCover C K).z from Subtype.ext rfl]
    exact hgenκ x
  let eM : ↥(B₀ ⊓ K₀) ≃* C.preimage (B ⊓ K) :=
    Subgroup.subgroupOfEquivOfLe (show C.preimage (B ⊓ K) ≤ G₀ from Subgroup.comap_mono hML)
  let : IsIrreducible ρ₀ :=
    (irreducible_comp_surjective_iff eM.toMonoidHom eM.surjective ρ).mpr hirrρ
  let : IsIrreducible κ₀ :=
    isIrreducible_of_restriction κ₀ (Subgroup.inclusion inf_le_right : ↥(B₀ ⊓ K₀) →* K₀)
  have hmatchA (i : Option J) (a : I' i) : ∃ j : AmbientRoot,
      (∀ t, kRA i (rotation i a t) = ξ j t) ∨
      (∀ t, kRA i (rotation i a t) = ξ j (-t)) := by
    cases i with
    | none => exact isEmptyElim a
    | some i =>
      let f₀ := factorMap (some i)
      let F := doubleCoverPullbackToTotal C f₀
      let iR := (factorConn (some i)).subtype.comp (compactConn (some i)).subtype
      let iA := (C.preimage K).subtype
      let r (a : I' (some i)) (t : ℝ) := iR (rotation (some i) a t)
      let u (b : AmbientRoot) (t : ℝ) := iA (ξ b t)
      have hquarterR (a b : I' (some i)) : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ t : ℝ,
          r b (Real.pi / 2) * r a t * (r b (Real.pi / 2))⁻¹ =
            r ((factorRootSystem i).reflectionPerm b a) (ε * t) := by
        obtain ⟨ε, hε, h⟩ := hquarter_H i a b
        exact ⟨ε, hε, fun t ↦ by simpa only [r, map_mul, map_inv] using congrArg iR (h t)⟩
      have hquarterA (a b : AmbientRoot) : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ t : ℝ,
          u b (Real.pi / 2) * u a t * (u b (Real.pi / 2))⁻¹ =
            u (ambientRootSystem.reflectionPerm b a) (ε * t) := by
        obtain ⟨ε, hε, h⟩ := hquarter a b
        exact ⟨ε, hε, fun t ↦ by simpa only [u, map_mul, map_inv] using congrArg iA (h t)⟩
      obtain ⟨b, ε, hε, h⟩ :=
        exists_map_liftedRotation_eq_or_reverse_of_simple (factorRootSystem i) ambientRootSystem (ΔH i)
          C f₀ (factorRootHom i) ambientRootHom (rootMap i) (factorCover (some i)) hC F
          (continuous_snd.comp continuous_subtype_val) (doubleCoverPullback_commutes C f₀)
          (hSL₂ i) r u
          (fun j ↦ (continuous_subtype_val.comp continuous_subtype_val).comp (hcγ (some i) j))
          (fun j ↦ continuous_subtype_val.comp (hcξ j))
          (fun j ↦ (congrArg iR (hγ₀ (some i) j)).trans iR.map_one)
          (fun j ↦ (congrArg iA (hξ₀ j)).trans iA.map_one)
          (hγproj i) hξproj (fun j t ↦ by simp only [u, hξneg, map_inv]) hquarterR hquarterA a
      rcases hε with rfl | rfl
      · refine ⟨b, Or.inl fun t ↦ Subtype.ext ?_⟩
        have ht := h t
        rw [one_mul] at ht
        exact ht
      · refine ⟨b, Or.inr fun t ↦ Subtype.ext ?_⟩
        have ht := h t
        rw [neg_one_mul] at ht
        exact ht
  let wR (i : Option J) := (doubleCoverPullbackToTotal C (factorMap i)).comp (factorConn i).subtype
  let jRA (i : Option J) : ↥(cartanConn i) →* C.preimage (B ⊓ K) :=
    (doubleCoverPullbackPreimageToAmbient C (factorMap i) (B ⊓ K)).comp ((factorConn i).subtype.subgroupComap (cartanFull i))
  have hcoordinate (D : Subgroup G₀) (D' : ∀ i, Subgroup (factorConn i))
      (hD : (D.comap S₀.subtype).comap p = Subgroup.pi Set.univ D')
      (i : Option J) (x : D' i) :
      ((factorProductSubgroupMap S₀ D p D' hD (Pi.mulSingle i x) : G₀) : X) =
        wR i (x : factorConn i) := by
    rw [factorProductSubgroupMap_mulSingle_coe_of_coordinate]
    have h := (DFunLike.congr_fun hprod (Pi.mulSingle i (x : factorConn i))).trans
      (MonoidHom.noncommPiCoprod_mulSingle u (hcomm := hcomm) i (x : factorConn i))
    exact (congrArg Subtype.val h).trans (DFunLike.congr_fun (hu i) (x : factorConn i))
  have hkP (i : Option J) (x : compactConn i) : k₀A (pK (Pi.mulSingle i x)) = kRA i x :=
    Subtype.ext (hcoordinate K₀ compactConn hK i x)
  let qR (i : Option J) := (factorMap i).comp (factorProjection i)
  have hqR (i : Option J) (x : (factorConn i)) : qR i x = C.proj (wR i x) :=
    (DFunLike.congr_fun (doubleCoverPullback_commutes C (factorMap i)) (x : (factorFull i))).symm
  have hrot (i : J) (x : C.preimage (B ⊓ K)) (a : I' (some i)) :
      (∀ t, (C.proj (x : X))⁻¹ * qR (some i) (rotation (some i) a t) * C.proj (x : X) =
        qR (some i) (rotation (some i) a t)) ∨
      (∀ t, (C.proj (x : X))⁻¹ * qR (some i) (rotation (some i) a t) * C.proj (x : X) =
        qR (some i) (rotation (some i) a (-t))) := by
    have hproj (t : ℝ) : qR (some i) (rotation (some i) a t) = C.proj (kRA (some i) (rotation (some i) a t)) :=
      hqR (some i) (rotation (some i) a t : (factorConn (some i)))
    obtain ⟨j, h | h⟩ := hmatchA (some i) a
    · have hf (t : ℝ) : qR (some i) (rotation (some i) a t) = C.proj (ξ j t) :=
        (hproj t).trans (congrArg (fun z : C.preimage K ↦ C.proj z) (h t))
      rcases hξconj x j with hconj | hconj
      · exact Or.inl (fun t ↦ by simpa only [hf] using hconj t)
      · exact Or.inr (fun t ↦ by simpa only [hf] using hconj t)
    · have hf (t : ℝ) : qR (some i) (rotation (some i) a t) = C.proj (ξ j (-t)) :=
        (hproj t).trans (congrArg (fun z : C.preimage K ↦ C.proj z) (h t))
      rcases hξconj x j with hconj | hconj
      · exact Or.inl (fun t ↦ by simpa only [hf] using hconj (-t))
      · exact Or.inr (fun t ↦ by simpa only [hf] using hconj (-t))
  let pB := factorProductSubgroupMap S₀ B₀ p (borelConn) hB
  have hlogProd (i : Option J) (x : (borelConn i)) :
      (ℓ₀ (pB (Pi.mulSingle i x))).toAdd = d' i (ℓConn i x).toAdd := by
    have hpx : (C.proj.comp G₀.subtype).subgroupComap B (pB (Pi.mulSingle i x)) =
        (qR i).subgroupComap B x :=
      Subtype.ext ((congrArg C.proj (hcoordinate B₀ borelConn hB i x)).trans (hqR i x).symm)
    change (ambientLog ((C.proj.comp (G₀).subtype).subgroupComap B (pB (Pi.mulSingle i x)))).toAdd =
      d' i (ℓ' i ((factorProjection i).subgroupComap (B.comap (factorMap i)) x)).toAdd
    rw [hpx]
    exact (hlog' i ((factorProjection i).subgroupComap (B.comap (factorMap i)) x)).symm
  let factorUnitarity (i : J) (compactType : Representation ℂ (compactFull (some i)) (T i).toSubmodule) : Prop :=
    let νF := νV.comp (d' (some i)).toLinearMap
    let P := normalizedPrincipalSeries 𝓘(ℝ, F' (some i)) (borelFull (some i)) (compactFull (some i))
      (mF i) (ℓF i) (σ i) (r' (some i)) νF
    let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
    IsUnitarizableDistinguishedConstituent P.toRepresentation
      (normalizedPrincipalSeriesLieAction 𝓘(ℝ, F' (some i)) (borelFull (some i)) (compactFull (some i))
        (mF i) (ℓF i) (σ i) (r' (some i)) νF) compactType
  have hFactor (i : J) :
      let D := factorCover (some i)
      let νF := νV.comp (d' (some i)).toLinearMap
      ∃ compactType : Representation ℂ (compactFull (some i)) (T i).toSubmodule,
        compactType.comp (Subgroup.inclusion inf_le_right) = σ i ∧
        (ConnectedSpace (factorFull (some i)) → OriginalLeviFullCompactData (EK := W' (some i))
          D (B' (some i)) (K' (some i))
          (fun a t ↦ (factorProjection (some i)) (rotation (some i) a t)) (σ i) compactType) ∧
        ((∃ s : H' (some i) →* factorFull (some i), Continuous s ∧ D.proj.comp s = MonoidHom.id _) →
          (factorUnitarity i compactType ↔ SphericalPrincipalSeriesUnitarizable (F := F' (some i))
            (B' (some i)) (K' (some i)) (m' (some i)) (ℓ' (some i)) (r' (some i)) νF)) ∧
        ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
          [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W]
          (τ : Representation ℂ (cartanConn (some i)) W) [IsIrreducible τ],
          (∃ e : IntertwiningMap τ (ρ.comp (jRA (some i))), Function.Injective e) →
          ∃ (compactRep : Representation ℂ (compactConn (some i)) W)
            (hμ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, W' (some i))) inferInstance compactRep),
          compactRep.comp (Subgroup.inclusion inf_le_right) = τ ∧
          HasRepresentationLevelAtMost inferInstance compactRep hμ
            (fun a ↦ rootCompactGenerator (I := 𝓘(ℝ, W' (some i))) (rotation (some i) a) (hγ₀ (some i) a))
            (1 / 2) ∧
          let P := normalizedPrincipalSeries 𝓘(ℝ, F' (some i)) (borelConn (some i)) (compactConn (some i))
            (m (some i)) (ℓConn (some i)) τ (r' (some i)) νF
          let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
          IsUnitarizableDistinguishedConstituent P.toRepresentation
            (normalizedPrincipalSeriesLieAction 𝓘(ℝ, F' (some i)) (borelConn (some i)) (compactConn (some i))
              (m (some i)) (ℓConn (some i)) τ (r' (some i)) νF) compactRep ↔ factorUnitarity i compactType := by
    let : ConnectedSpace (H' (some i)) := product.base_connected i
    let : Finite (factorMap (some i)).ker := product.base_finite_kernel i
    let : IsIrreducible (σ i) := hσ i
    let : SimplyConnectedSpace (m (some i)).ker := hsimplyR (some i)
    let connR : ConnectedSpace (m (some i)).ker := inferInstance
    exact originalLeviFactor_exists_compactType_and_unitarizable_iff
      (F := F' (some i)) (EB := J' (some i)) (EK := W' (some i)) (Eₖ := E_KC)
      C (factorMap (some i)) B K κ hκ ξ hsξ hξ₀ hξneg hκlevel hκend (hlift i)
      ambientLog (d' (some i)).toLinearMap (hdFactor i) (r' (some i)) (νV.comp (d' (some i)).toLinearMap)
      hirrρ hzρ (product.full_projection_covering i) (hclass i) (hsq i)
      (m' (some i)) (hm' (some i)) (hret' (some i))
      (bF i) (kF i) (hBKF i) (hbF i) (hkF i)
      (mF i) (m (some i)) (connF := hConnF i) (connR := connR) (hmF i) (hm (some i)) (hretF i) (hretR (some i)) (ℓ' (some i)) (hℓF i)
      (fun x ↦ hlog' (some i) ((factorCover (some i)).proj.subgroupComap (B' (some i)) x))
      (rotation (some i)) (hsγ (some i)) (hγ₀ (some i)) (hγmul (some i)) (hγper (some i))
      (hγgen (some i)) (endR (some i)) (hend (some i)) (hgenEnd i) (hmatchA (some i)) (hrot i)
      (σ i) (hσemb i)
  choose compactType hη hcompactData hsplitCompare hcompare using hFactor
  let hI := (exists_factorProductCartanMap S₀ B₀ K₀ p (borelConn) (compactConn)
    cartanConn (fun _ ↦ rfl) hB hK)
  let qM := factorProductSubgroupMap S₀ (B₀ ⊓ K₀) p cartanConn hI.choose
  let qi (i : Option J) := qM.comp (MonoidHom.mulSingle (fun j ↦ ↥(cartanConn j)) i)
  have hρcoord (i : Option J) : ρ₀.comp (qi i) = ρ.comp (jRA i) := by
    apply MonoidHom.ext
    intro x
    have hx : eM (qi i x) = jRA i x :=
      Subtype.ext (hcoordinate (B₀ ⊓ K₀) cartanConn hI.choose i x)
    exact congrArg ρ hx
  refine ⟨mF, compactType, hmF, hConnF, hretF, hprojF, hη, ?_, ?_, ?_⟩
  · intro i hconn
    have h : OriginalLeviFullCompactData (EK := W' (some i)) (factorCover (some i))
        (B' (some i)) (K' (some i))
        (fun a t ↦ (factorProjection (some i)) (rotation (some i) a t)) (σ i) (compactType i) := hcompactData i hconn
    have hrotEq : (fun a t ↦ (factorProjection (some i)) (rotation (some i) a t)) =
        (fun a t ↦ factorRootHom i a (sl2Rotation t)) :=
      funext fun a ↦ funext (hγproj i a)
    rw [hrotEq] at h
    exact h
  · intro i hs
    exact hsplitCompare i hs
  let jB (i : Option J) : cartanConn i →* borelConn i := Subgroup.inclusion inf_le_left
  let iK (i : Option J) : cartanConn i →* compactConn i := Subgroup.inclusion inf_le_right
  let i₀ : ↥(B₀ ⊓ K₀) →* K₀ := Subgroup.inclusion inf_le_right
  let P₀ := normalizedPrincipalSeries (VectorChart LeviModel) B₀ K₀ m₀ ℓ₀ ρ₀ r₀ νV
  let : AddCommGroup P₀.toSubmodule := Submodule.addCommGroup (R := ℂ) P₀.toSubmodule
  let d₀ := normalizedPrincipalSeriesLieAction (VectorChart LeviModel) B₀ K₀ m₀ ℓ₀ ρ₀ r₀ νV
  let FullUnitary (i : J) := factorUnitarity i (compactType i)
  let FactorUnitary : Option J → Prop :=
    fun i ↦ i.elim (∀ X : Z, (νV (X : V)).re = 0) FullUnitary
  have hc : pK.comp (MonoidHom.piMap iK) = i₀.comp qM := hI.choose_spec.2.symm
  let hlocK := isLocalHomeomorph_factorProductSubgroupMap S₀ K₀ p compactConn hK
    (inferInstance : Fact (IsOpen (S₀ : Set G₀))).out hcover
  let := localHomeomorphPullbackChartedSpace (V := LeviCompactModel) hlocK
  have smoothK := covering_product_subgroup_smooth_factor_maps
    (E := LeviModel) (ED := LeviCompactModel) (E' := F') (ED' := W') S₀ K₀ p hcover compactConn hK kR hkR
  have extend :
    ∀ (i : Option J) (τ : FDRep ℂ (cartanConn i)), IsIrreducible τ.ρ →
      (∃ e : IntertwiningMap τ.ρ (ρ₀.comp (qi i)), Function.Injective e) →
      ∃ (compactRep : Representation ℂ (compactConn i) τ)
        (hμ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, W' i)) inferInstance compactRep),
        compactRep.comp (iK i) = τ.ρ ∧
        HasRepresentationLevelAtMost inferInstance compactRep hμ
          (fun a ↦ rootCompactGenerator (I := 𝓘(ℝ, W' i)) (rotation i a) (hγ₀ i a)) (1 / 2) ∧
        let factorParameter := νV.comp (d' i).toLinearMap
        let P := normalizedPrincipalSeries 𝓘(ℝ, F' i) (borelConn i) (compactConn i) (m i) (ℓConn i) τ.ρ (r' i) factorParameter
        let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
        let dP := normalizedPrincipalSeriesLieAction 𝓘(ℝ, F' i)
          (borelConn i) (compactConn i) (m i) (ℓConn i) τ.ρ (r' i) factorParameter
        (IsUnitarizableDistinguishedConstituent P.toRepresentation dP compactRep ↔ FactorUnitary i) := by
    intro i τ hτ hemb
    cases i with
    | none =>
      have hk (x : compactConn none) : (x : factorConn none) = 1 := by
        exact Subgroup.mem_bot.mp
          ((congrArg (fun H : Subgroup (factorConn none) ↦ (x : factorConn none) ∈ H) hKZ).mp x.property)
      let : Subsingleton ↥(compactConn none) := ⟨fun x y ↦ Subtype.ext ((hk x).trans (hk y).symm)⟩
      let : IsIrreducible τ.ρ := hτ
      have hBZ' : Function.Surjective (borelConn none).subtype :=
        fun g ↦ ⟨⟨g, hBZ.symm ▸ Subgroup.mem_top g⟩, rfl⟩
      have hCentral :=
        splitCentralPrincipalSeries_selectedCompact_and_unitarity_iff_of_borel_logarithm
          (E := F' none) (borelConn none) (compactConn none) hBZ' (m none) (ℓConn none) (hℓ none) (hnorm none).1 τ.ρ
          (fun a ↦ rootCompactGenerator (I := 𝓘(ℝ, W' none)) (rotation none a) (hγ₀ none a))
          (νV.comp (d' none).toLinearMap)
      have hμ := hCentral.choose
      have hres := hCentral.choose_spec.1
      have hlevel := hCentral.choose_spec.2.1
      have hunit := hCentral.choose_spec.2.2
      have hZ : (∀ x, (νV (d' none x)).re = 0) ↔ ∀ x : Z, (νV (x : V)).re = 0 := by
        constructor
        · intro h x
          have hy : (x : V) ∈ (d' none).toLinearMap.range := hdZ.symm ▸ x.property
          exact hy.elim fun y e ↦ (congrArg (fun v : V ↦ (νV v).re) e).symm.trans (h y)
        · intro h y
          exact h ⟨d' none y, hdZ ▸ (show d' none y ∈ (d' none).toLinearMap.range from ⟨y, rfl⟩)⟩
      refine ⟨Representation.trivial ℂ (compactConn none) τ, hμ, hres, hlevel.mono (by norm_num), ?_⟩
      dsimp only
      rw [hrZ]
      exact hunit.trans hZ
    | some i =>
      let : IsIrreducible τ.ρ := hτ
      have hEmb := congrArg (fun σ₀ : Representation ℂ (cartanConn (some i)) U ↦
        ∃ e : IntertwiningMap τ.ρ σ₀, Function.Injective e) (hρcoord (some i))
      exact hcompare i τ.ρ (hEmb.mp hemb)
  let : Nontrivial κ₀.asModule := IsSimpleModule.nontrivial (MonoidAlgebra ℂ K₀) κ₀.asModule
  let : Nontrivial U := κ₀.asModuleEquiv.symm.toEquiv.nontrivial
  choose s hrot using fun x : (Σ i, I' i) ↦ hmatchA x.1 x.2
  have hSplit := exists_split_externalPiTensorProduct_of_nonzero_cartan_pullback qM ρ₀
  let δ := hSplit.choose
  have hδ := hSplit.choose_spec.1
  have hπ := hSplit.choose_spec.2.1
  have hUV := hSplit.choose_spec.2.2
  let u := hUV.choose
  let v := hUV.choose_spec.choose
  have hvu := hUV.choose_spec.choose_spec
  have hemb (i : Option J) : ∃ l : IntertwiningMap (δ i).ρ (ρ₀.comp (qi i)), Function.Injective l :=
    exists_cartanFactorEmbedding_of_piTensor_summand δ hδ qM ρ₀ u hvu.injective i
  choose compactRep hμ hres hlevel hFactorUnitary using fun i ↦ extend i (δ i) (hδ i) (hemb i)
  let σ i := normalizedInducingRepresentation (m i) (ℓConn i) (δ i).ρ (r' i)
    (νV.comp (d' i).toLinearMap)
  let P i := normalizedPrincipalSeries 𝓘(ℝ, F' i) (borelConn i) (compactConn i)
    (m i) (ℓConn i) (δ i).ρ (r' i) (νV.comp (d' i).toLinearMap)
  let : ∀ i, AddCommGroup (P i).toSubmodule :=
    fun i ↦ Submodule.addCommGroup (R := ℂ) (P i).toSubmodule
  let dF i := differentiatedInducedAction (I := 𝓘(ℝ, F' i)) (compactConn i).subtype (borelConn i).subtype (σ i)
  let (i : Option J) : IsIrreducible (δ i).ρ := hδ i
  have hκv := (isSmoothFiniteRepresentation_iff_contMDiff inferInstance κ₀
    (LinearEquiv.refl ℂ U)).mp hκ₀
  have hSeries := normalizedPrincipalSeries_properties_of_cartan_retraction
    B₀ K₀ (B₀ ⊓ K₀) rfl m₀ ℓ₀ hm₀ hℓ₀ hret₀ hℓM b₀ k₀ hBK₀ hb₀ hk₀
    ρ₀ κ₀ hκv rfl r₀ νV
  have hOrbit := exists_normalizedPrincipalSeries_compactOrbit_of_cartan_retraction
    B₀ K₀ (B₀ ⊓ K₀) rfl m₀ ℓ₀ hm₀ hℓ₀ hret₀ hℓM b₀ k₀ hBK₀ hb₀ hk₀
    ρ₀ κ₀ hκ' rfl r₀ νV
  let O := hOrbit.choose
  have hF (i : Option J) : HasDistinguishedJointTypeSubquotient
      (compactRep i) (P i).toRepresentation (dF i) := by
    have hμ' : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, W' i)) inferInstance (compactRep i) :=
      smoothFiniteRepresentation_change_realScalars inferInstance (compactRep i) (hμ i)
    have hμv := (isSmoothFiniteRepresentation_iff_contMDiff inferInstance (compactRep i)
      (LinearEquiv.refl ℂ (δ i))).mp hμ'
    exact (normalizedPrincipalSeries_properties_of_cartan_retraction
      (borelConn i) (compactConn i) (cartanConn i) rfl (m i) (ℓConn i) (hm i) (hℓ i)
      (DFunLike.congr_fun (hretR i)) (hℓR i) (bR i) (kR i) (hBKR i) (hbR i) (hkR i)
      ((δ i).ρ) (compactRep i) hμv (hres i) (r' i) (νV.comp (d' i).toLinearMap)).2.2.2
  have hσ (i : Option J) :
      letI := complexModuleReal (δ i)
      letI := complexModuleScalarTower (δ i)
      IsSmoothFiniteRepresentation (I := 𝓘(ℝ, J' i)) inferInstance (σ i) := by
    let : DiscreteTopology (cartanConn i) := Finite.instDiscreteTopology
    have hs : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, J' i)) inferInstance (σ i) :=
      (isSmoothFiniteRepresentation_iff_contMDiff inferInstance (σ i)
        (LinearEquiv.refl ℂ (δ i))).mpr
        (contMDiff_normalizedInducingRepresentation 𝓘(ℝ, J' i) (m i) (ℓConn i) ((δ i).ρ)
          (r' i) (νV.comp (d' i).toLinearMap) (hm i) (hℓ i))
    exact smoothFiniteRepresentation_change_realScalars inferInstance (σ i) hs
  let hOpen := (inferInstance : Fact (IsOpen (S₀ : Set G₀))).out
  let hlocB := isLocalHomeomorph_factorProductSubgroupMap S₀ B₀ p borelConn hB hOpen hcover
  have hqB : (Subgroup.inclusion inf_le_left).comp qM = pB.comp (MonoidHom.piMap jB) :=
    hI.choose_spec.1
  let mProd := MonoidHom.piMap m
  let kerMap : (∀ i, (m i).ker) → mProd.ker := fun x ↦
    ⟨fun i ↦ x i, funext (fun i ↦ (x i).property)⟩
  have hkerMap : Function.Surjective kerMap := fun x ↦
    ⟨fun i ↦ ⟨x.val i, congrFun (show mProd x.val = 1 from x.property) i⟩, rfl⟩
  let : ConnectedSpace mProd.ker :=
    hkerMap.connectedSpace ((continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i)).subtype_mk _)
  have hretProd : mProd.comp (MonoidHom.piMap jB) = MonoidHom.id (∀ i, cartanConn i) :=
    MonoidHom.ext fun x ↦ funext fun i ↦ DFunLike.congr_fun (hretR i) (x i)
  have hMprod : (m₀.comp pB).comp (MonoidHom.piMap jB) = qM := by
    apply MonoidHom.ext
    intro x
    change m₀ (pB (MonoidHom.piMap jB x)) = qM x
    exact (congrArg m₀ (DFunLike.congr_fun hqB x).symm).trans (hret₀ (qM x))
  have hmProd := compactCartanRetraction_comp_eq_of_connected_ker
    m₀ mProd (MonoidHom.piMap jB) hretProd pB hlocB.continuous hm₀ qM hMprod
  have hlogAdd (b : ∀ i, borelConn i) : (ℓ₀ (pB b)).toAdd = ∑ i, d' i (ℓConn i (b i)).toAdd :=
    (vectorCharacter_pi_toAdd (ℓ₀.comp pB) b).trans
      (Finset.sum_congr rfl fun i _ ↦ hlogProd i (b i))
  let := localHomeomorphPullbackChartedSpace (V := LeviBorelModel) hlocB
  let := localHomeomorphPullback_lieGroup (V := LeviBorelModel) pB hlocB
  have smoothB := covering_product_subgroup_smooth_factor_maps
    (E := LeviModel) (ED := LeviBorelModel) (E' := F') (ED' := J') S₀ B₀ p hcover borelConn hB bR hbR
  have hr := positiveRootSum_restrict_of_product_covering_logarithmic_traces
    pB smoothB.1 smoothB.2.1 smoothB.2.2.1 (fun b ↦ (ℓ₀ b).toAdd) (fun i b ↦ (ℓConn i b).toAdd)
    hℓ₀ hℓ d' hlogProd r₀ r' (fun i ↦ (hnorm i).1) htrace (fun i ↦ (hnorm i).2)
  let cartanTensor := externalPiTensorProduct (fun i ↦ (δ i).ρ)
  let : IsSimpleModule ℂ[∀ i, cartanConn i] cartanTensor.asModule := (irreducible_iff_isSimpleModule_asModule cartanTensor).mp hπ
  let : Nontrivial cartanTensor.asModule := IsSimpleModule.nontrivial ℂ[∀ i, cartanConn i] cartanTensor.asModule
  let : Nontrivial (⨂[ℂ] i, δ i) := cartanTensor.asModuleEquiv.symm.toEquiv.nontrivial
  let σ₀ := normalizedInducingRepresentation m₀ ℓ₀ ρ₀ r₀ νV
  have hMaps :=
    exists_normalizedInducingRepresentation_piProduct_split_of_cartan_maps
      m₀ m ℓ₀ ℓConn ρ₀ (fun i ↦ (δ i).ρ) r₀ r' νV pB qM (fun i ↦ (d' i).toLinearMap) (DFunLike.congr_fun hmProd) hlogAdd hr u v hvu
  let j := hMaps.choose
  let rCartan := hMaps.choose_spec.choose
  have hMapsSpec := hMaps.choose_spec.choose_spec
  let π := externalPiTensorProduct compactRep
  let iKProd := MonoidHom.piMap iK
  have hCartanK : π.comp iKProd = cartanTensor :=
    externalPiTensorProduct_comp_factors compactRep iK (fun i ↦ (δ i).ρ) hres
  let aCartan := intertwiner_source_eq hCartanK u
  let : IsIrreducible (π.comp iKProd) := (congrArg Representation.IsIrreducible hCartanK).mpr hπ
  let I_K := 𝓘(ℝ, LeviCompactModel)
  let I_F (i : Option J) := 𝓘(ℝ, W' i)
  let rotPi (j : Σ i, I' i) (t : ℝ) := MonoidHom.mulSingle (fun i ↦ ↥(compactConn i)) j.1 (rotation j.1 j.2 t)
  let hω₀ (j : Σ i, I' i) : rotPi j 0 = 1 :=
    (congrArg (MonoidHom.mulSingle _ j.1) (hγ₀ j.1 j.2)).trans (map_one _)
  have hωSmooth (j : Σ i, I' i) : ContMDiff 𝓘(ℝ, ℝ) I_K ∞ (rotPi j) :=
    (smoothK.2.2.1 j.1).comp (hsγ j.1 j.2)
  have hωMul (j : Σ i, I' i) (x y : ℝ) : rotPi j (x + y) = rotPi j x * rotPi j y := by
    simp only [rotPi, hγmul, map_mul]
  have hωPeriod (j : Σ i, I' i) : rotPi j (4 * Real.pi) = 1 :=
    (congrArg (MonoidHom.mulSingle _ j.1) (hγper j.1 j.2)).trans (map_one _)
  let W := ⨂[ℂ] i, δ i
  let F := Fin (Module.finrank ℂ W) → ℂ
  let e : W ≃ₗ[ℂ] F := (Module.finBasis ℂ W).equivFun
  let : Module ℝ W := complexModuleReal W
  let : IsScalarTower ℝ ℂ W := complexModuleScalarTower W
  let normW : NormedAddCommGroup W := NormedAddCommGroup.induced W F e.toAddMonoidHom e.injective
  let : SeminormedAddCommGroup W := normW.toSeminormedAddCommGroup
  let : NormedSpace ℂ W := NormedSpace.induced ℂ W F e.toLinearMap
  let : NormedSpace ℝ W := NormedSpace.induced ℝ W F (e.toLinearMap.restrictScalars ℝ)
  have hπSmooth := isSmoothFiniteRepresentation_externalPiTensorProduct I_K I_F smoothK.2.1 compactRep hμ
  have hπLevel (j : Σ i, I' i) (z : ℂ)
      (hz : (imaginaryFiniteRepresentationDifferential inferInstance π hπSmooth
        (rootCompactGenerator (I := I_K) (rotPi j) (hω₀ j))).HasEigenvalue z) : ‖z‖ ≤ 1 / 2 := by
    apply (hlevel j.1).2 j.2 z
    let i := j.1
    obtain ⟨n, e, he⟩ := externalPiTensorProduct_single_coordinates compactRep i
    let F a := (Finsupp.lapply a).comp e.toLinearMap
    apply hasEigenvalue_of_intertwining_coordinates _ _ e _ hz
    intro v a
    exact imaginaryFiniteRepresentationDifferential_intertwines_of_curves inferInstance inferInstance
      π (compactRep i) hπSmooth (hμ i) (rotPi j) (rotation i j.2) (hωSmooth j) (hsγ i j.2) (hω₀ j) (hγ₀ i j.2)
      (F a) (fun t y ↦ he (rotation i j.2 t) y a) v
  have hκPiLevel := hasRepresentationLevelAtMost_comp_of_restricted_or_reversed_rotations
    inferInstance κ hκ (k₀A.comp pK) (hK_A.comp smoothK.1.contMDiff) s ξ rotPi
    hsξ hωSmooth hξ₀ hω₀
    (fun j ↦ (hrot j).imp
      (fun h t ↦ (hkP j.1 (rotation j.1 j.2 t)).trans (h t))
      (fun h t ↦ (hkP j.1 (rotation j.1 j.2 t)).trans (h t)))
    (1 / 2) hκlevel
  have hTensorEndpoints (j : Σ i, I' i) (v : ⨂[ℂ] i, δ i) :
      aCartan (π (rotPi j Real.pi) v) = (κ₀.comp pK) (rotPi j Real.pi) (aCartan v) := by
    let z : ∀ i, cartanConn i := Pi.mulSingle j.1 (endR j.1 j.2)
    have hz : iKProd z = rotPi j Real.pi :=
      ((Pi.mulSingle_op (fun i ↦ iK i) (fun i ↦ (iK i).map_one) j.1 (endR j.1 j.2)).symm).trans
        (congrArg (Pi.mulSingle (M := fun i ↦ ↥(compactConn i)) j.1) (hend j.1 j.2))
    rw [← hz]
    change aCartan ((π.comp iKProd) z v) = κ₀ (pK (iKProd z)) (aCartan v)
    exact (aCartan.isIntertwining _ _ z v).trans
      (congrArg (fun k : K₀ ↦ κ₀ k (aCartan v)) (DFunLike.congr_fun hc z).symm)
  have hbTensorEquiv := intertwines_of_pseudospherical_rotation_endpoints inferInstance inferInstance
    π (κ₀.comp pK) hπSmooth (hκ₀.comp pK smoothK.1.contMDiff) rotPi hωSmooth hω₀ hωMul hωPeriod
    hπLevel hκPiLevel.2 (closure_piCompactRotations_eq_top rotation hγgen) aCartan.toLinearMap hTensorEndpoints
  let bTensor : IntertwiningMap π (κ₀.comp pK) := ⟨aCartan.toLinearMap, fun k ↦ LinearMap.ext (hbTensorEquiv k)⟩
  have hbTensor : Function.Injective bTensor := hvu.injective
  have hCartan (i : Option J) : (σ i).comp (jB i) = (δ i).ρ := by
    change (normalizedInducingRepresentation (m i) (ℓConn i) (δ i).ρ (r' i)
      (νV.comp (d' i).toLinearMap)).comp (jB i) = (δ i).ρ
    rw [normalizedInducingRepresentation_comp _ _ _ _ _ _ (hℓR i),
      hretR i, MonoidHom.comp_id]
  let σₚ := externalPiTensorProduct σ
  have hC : σₚ.comp (MonoidHom.piMap jB) = π.comp iKProd :=
    (externalPiTensorProduct_comp_factors σ jB (fun i ↦ (δ i).ρ) hCartan).trans hCartanK.symm
  have hσₚ := isSmoothFiniteRepresentation_externalPiTensorProduct 𝓘(ℝ, LeviBorelModel)
    (fun i ↦ 𝓘(ℝ, J' i)) smoothB.2.1 σ hσ
  have hProduct := isUnitarizableDistinguishedConstituent_iff_of_levi_covering_product
    (ι := Option J) (G₀ := ↥G₀) (U₀ := U) (W := W) (G := fun i ↦ ↥(factorConn i))
    (V := fun i ↦ ↥(δ i)) (U := fun i ↦ ↥(δ i))
    (E₀ := LeviModel) (Eᵦ := LeviBorelModel) (Eₖ := LeviCompactModel) (E' := F') (Eᵦ' := J') (Eₖ' := W')
    B₀ K₀ S₀ hK₀ hBS p hp hcover borelConn compactConn cartanConn (fun _ ↦ rfl)
  have hReps := hProduct hB hK bR kR hBKR hbR hkR σ₀ κ₀ hκ' σ compactRep
    σₚ (Representation.Equiv.refl _) π (Representation.Equiv.refl _)
  have hU := hReps j rCartan bTensor O
      (smoothFiniteRepresentation_change_realScalars inferInstance σₚ hσₚ)
      (smoothFiniteRepresentation_change_realScalars inferInstance π hπSmooth)
      hC hMapsSpec.2.2 hbTensor hMapsSpec.1 hOrbit.choose_spec.2 hSeries.2.2.2 hSeries.2.2.1 hF
  refine hU.trans ⟨?_, ?_⟩
  · intro h
    exact ⟨(hFactorUnitary none).mp (h none), fun i ↦ (hFactorUnitary (some i)).mp (h (some i))⟩
  · intro h i
    exact (hFactorUnitary i).mpr (i.rec h.1 h.2)

end Langlands.RealCoveringGroups
