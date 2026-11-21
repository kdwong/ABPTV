import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductSelectedUnitarity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviFactorConstituentUnitarity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviInducingData
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviProductGeometry
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ImaginaryLeviComponents
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviSplitCentralFactor
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviFactorRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.MultiplicityFreeEmbedding

/-! # The full simple-factor tests on the original covering Levi -/

noncomputable section

open LieAlgebra LieGroups RealCoveringGroup Representation
open scoped ContDiff Manifold MonoidAlgebra

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local instance originalLeviFullFactor_minSmoothness : ENat.LEInfty (minSmoothness ℝ 3) :=
  ⟨by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩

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

set_option backward.isDefEq.respectTransparency false in
private theorem originalLevi_logarithm_pullback
    {D B E_D E_B A : Type*}
    [Group D] [TopologicalSpace D] [Group B] [TopologicalSpace B]
    [NormedAddCommGroup E_D] [NormedSpace ℝ E_D] [FiniteDimensional ℝ E_D]
    [NormedAddCommGroup E_B] [NormedSpace ℝ E_B] [FiniteDimensional ℝ E_B]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [ChartedSpace E_D D] [LieGroup 𝓘(ℝ, E_D) ∞ D]
    [ChartedSpace E_B B] [LieGroup 𝓘(ℝ, E_B) ∞ B]
    (q : D →* B) (hq : IsLocalDiffeomorph 𝓘(ℝ, E_D) 𝓘(ℝ, E_B) ∞ q)
    (ℓ : B →* Multiplicative A) (r : Finset (A →ₗ[ℝ] ℝ))
    (hℓ : ContMDiff 𝓘(ℝ, E_B) 𝓘(ℝ, A) ∞ (fun x ↦ (ℓ x).toAdd)) :
    let D_B := mfderiv 𝓘(ℝ, E_B) 𝓘(ℝ, A) (fun x ↦ (ℓ x).toAdd) 1
    let D_D := mfderiv 𝓘(ℝ, E_D) 𝓘(ℝ, A) (fun x ↦ ((ℓ.comp q) x).toAdd) 1
    let 𝔟 := GroupLieAlgebra 𝓘(ℝ, E_B) B
    let 𝔡 := GroupLieAlgebra 𝓘(ℝ, E_D) D
    Function.Surjective D_B →
    (∀ X : 𝔟, (∑ α ∈ r, α) (D_B X) = LinearMap.trace ℝ 𝔟 (LieAlgebra.ad ℝ 𝔟 X)) →
    Function.Surjective D_D ∧
    (∀ X : 𝔡, (∑ α ∈ r, α) (D_D X) = LinearMap.trace ℝ 𝔡 (LieAlgebra.ad ℝ 𝔡 X)) := by
  intro D_B D_D 𝔟 𝔡 hsurj htrace
  let : CompleteSpace E_D := FiniteDimensional.complete ℝ E_D
  let : CompleteSpace E_B := FiniteDimensional.complete ℝ E_B
  obtain ⟨e, _, he, _, _⟩ :=
    exists_real_complex_lieEquiv_of_localDiffeomorph 𝓘(ℝ, E_D) 𝓘(ℝ, E_B) q hq
  have hD (X : 𝔡) : D_D X = D_B (e X) := by
    rw [he]
    exact mfderiv_comp_apply_of_eq (x := (1 : D)) (hℓ.mdifferentiableAt (by simp))
      (hq.contMDiff.mdifferentiableAt (by simp)) q.map_one X
  refine ⟨?_, ?_⟩
  · intro a
    obtain ⟨X, hX⟩ := hsurj a
    obtain ⟨Y, hY⟩ := e.surjective X
    exact ⟨Y, (hD Y).trans (hY ▸ hX)⟩
  · intro X
    rw [hD, htrace, ← LieAlgebra.conj_ad_apply, LinearMap.trace_conj']

private theorem originalLevi_logarithm_trivial_on_finite
    {M A : Type*} [Group M] [Finite M] [AddCommGroup A] [Module ℝ A]
    (ℓ : M →* Multiplicative A) : ℓ = 1 :=
  vectorCharacter_eq_of_finiteIndex_eqOn (⊥ : Subgroup M) ℓ 1
    (fun x hx ↦ by rw [Subgroup.mem_bot.mp hx]; simp)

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

set_option backward.isDefEq.respectTransparency false in
/-- The covering Levi Borel has the logarithmic normalization of the
original linear Levi Borel. Both logarithms are the restriction of the
same ambient logarithm along the indicated homomorphisms.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem originalCoveringLeviBorel_normalization
    {G X E A : Type*} [Group G] [TopologicalSpace G]
    [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    (C : AlgebraicDoubleCover G X) (B L : Subgroup G)
    (hC : IsCoveringMap (C.proj : X → G))
    [ChartedSpace E (B.subgroupOf L)] [LieGroup 𝓘(ℝ, E) ∞ (B.subgroupOf L)]
    (ℓ : B →* Multiplicative A) (r : Finset (A →ₗ[ℝ] ℝ)) :
    let D := B.subgroupOf L
    let p := C.proj.subgroupComap L
    let Q := D.comap p
    let hQ := ((preimage_proj_isCoveringMap C L hC).restrictPreimage (D : Set L)).isLocalHomeomorph
    let : ChartedSpace E Q := localHomeomorphPullbackChartedSpace hQ
    let : LieGroup 𝓘(ℝ, E) ∞ Q := localHomeomorphPullback_lieGroup (p.subgroupComap D) hQ
    let ℓD := ℓ.comp (L.subtype.subgroupComap B)
    let ℓQ := ℓ.comp ((C.proj.comp (C.preimage L).subtype).subgroupComap B)
    let dD := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, A) (fun x : D ↦ (ℓD x).toAdd) 1
    let dQ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, A) (fun x : Q ↦ (ℓQ x).toAdd) 1
    let 𝔡 := GroupLieAlgebra 𝓘(ℝ, E) D
    let 𝔮 := GroupLieAlgebra 𝓘(ℝ, E) Q
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, A) ∞ (fun x : D ↦ (ℓD x).toAdd) →
    Function.Surjective dD →
    (∀ Y : 𝔡, (∑ α ∈ r, α) (dD Y) = LinearMap.trace ℝ 𝔡 (LieAlgebra.ad ℝ 𝔡 Y)) →
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, A) ∞ (fun x : Q ↦ (ℓQ x).toAdd) ∧
    Function.Surjective dQ ∧
    ∀ Y : 𝔮, (∑ α ∈ r, α) (dQ Y) = LinearMap.trace ℝ 𝔮 (LieAlgebra.ad ℝ 𝔮 Y) := by
  intro D p Q hQ cQ lQ ℓD ℓQ dD dQ 𝔡 𝔮 hℓD hsurj htrace
  let := cQ
  let := lQ
  let q := p.subgroupComap D
  have hq : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (q : Q → D) :=
    localHomeomorphPullback_isLocalDiffeomorph (U := Q) (B := D) (f := q) hQ
  have hℓ : ℓQ = ℓD.comp q := by
    ext x
    rfl
  rw [hℓ]
  refine ⟨hℓD.comp hq.contMDiff, ?_⟩
  exact originalLevi_logarithm_pullback q hq ℓD r hℓD hsurj htrace

section

variable {ι G X : Type*} [Fintype ι] [DecidableEq ι]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X]
  (C : AlgebraicDoubleCover G X) (B K L : Subgroup G)
  {H : Option ι → Type*} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
  [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)]
  (g : ∀ i, H i →* L)

set_option quotPrecheck false in
local notation "f" => (fun i ↦ L.subtype.comp (g i))
set_option quotPrecheck false in
local notation "G₀" => C.preimage L
set_option quotPrecheck false in
local notation "B₀" => (preimageCover C L).preimage (B.subgroupOf L)
set_option quotPrecheck false in
local notation "K₀" => (preimageCover C L).preimage (K.subgroupOf L)
local notation "S₀" => Subgroup.connectedComponentOfOne (C.preimage L)
set_option quotPrecheck false in
local notation "k₀A" =>
  ((C.preimage L).subtype.subgroupComap (C.preimage K) : K₀ →* C.preimage K)
set_option quotPrecheck false in
local notation "i₀A" => Subgroup.inclusion (show C.preimage (B ⊓ K) ≤ C.preimage K from Subgroup.comap_mono inf_le_right)
local notation "D[" i "]" => doubleCoverPullback C (f i)
local notation "P[" i "]" => doubleCoverPullbackSubgroup C (f i)
local notation "R[" i "]" => Subgroup.connectedComponentOfOne (doubleCoverPullbackSubgroup C (f i))
set_option quotPrecheck false in
local notation "s[" i "]" => (D[i]).proj.comp (R[i]).subtype
set_option quotPrecheck false in
local notation "Bᵣ[" i "]" => (B.comap (f i)).comap (s[i])
set_option quotPrecheck false in
local notation "Kᵣ[" i "]" => (K.comap (f i)).comap (s[i])
local notation "Mᵣ[" i "]" => ((Bᵣ[i]) ⊓ (Kᵣ[i]) : Subgroup (R[i]))
set_option quotPrecheck false in
local notation "BF[" i "]" => (D[i]).preimage (B.comap (f i))
set_option quotPrecheck false in
local notation "KF[" i "]" => (D[i]).preimage (K.comap (f i))
local notation "MF[" i "]" => ((BF[i]) ⊓ (KF[i]) : Subgroup (P[i]))
set_option quotPrecheck false in
local notation "Bbase[" i "]" => B.comap (f i)
set_option quotPrecheck false in
local notation "Kbase[" i "]" => K.comap (f i)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 9000000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- On the original covering Levi, the distinguished constituent is
unitarizable if and only if the central parameter is purely imaginary
and the specified full simple-factor constituents are unitarizable.
The inducing data are lifted from the original linear Levi and the
original factor Borels through the given covering projections. Each
full Cartan coefficient is an irreducible constituent of the original
ambient restriction. The compact extensions are chosen before the
Cartan tensor on the product is selected.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem originalLevi_unitarizable_iff_splitCenter_and_full_factors
    {E₀ Eᵦ Eₖ E_A U A₀ J EndA : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace E₀] [FiniteDimensional ℝ E₀]
    [NormedAddCommGroup Eᵦ] [NormedSpace ℝ Eᵦ] [FiniteDimensional ℝ Eᵦ]
    [NormedAddCommGroup Eₖ] [NormedSpace ℝ Eₖ] [FiniteDimensional ℝ Eₖ]
    [NormedAddCommGroup E_A] [NormedSpace ℝ E_A] [FiniteDimensional ℝ E_A]
    [NormedAddCommGroup U] [NormedSpace ℂ U] [NormedSpace ℝ U]
    [IsScalarTower ℝ ℂ U] [Module.Finite ℂ U]
    [NormedAddCommGroup A₀] [NormedSpace ℝ A₀] [FiniteDimensional ℝ A₀]
    [NormedRing EndA] [NormedAlgebra ℝ EndA] [CompleteSpace EndA]
    {E' Eᵦ' Eₖ' A I : Option ι → Type*}
    [∀ i, NormedAddCommGroup (E' i)] [∀ i, NormedSpace ℝ (E' i)]
    [∀ i, CompleteSpace (E' i)] [∀ i, FiniteDimensional ℝ (E' i)]
    [∀ i, NormedAddCommGroup (Eᵦ' i)] [∀ i, NormedSpace ℝ (Eᵦ' i)]
    [∀ i, FiniteDimensional ℝ (Eᵦ' i)]
    [∀ i, NormedAddCommGroup (Eₖ' i)] [∀ i, NormedSpace ℝ (Eₖ' i)]
    [∀ i, FiniteDimensional ℝ (Eₖ' i)]
    [∀ i, NormedAddCommGroup (A i)] [∀ i, NormedSpace ℝ (A i)] [∀ i, FiniteDimensional ℝ (A i)]
    (hM : B ⊓ K ≤ L)
    [ChartedSpace E₀ L] [LieGroup 𝓘(ℝ, E₀) ∞ L]
    [HasCentralRadical ℝ (GroupLieAlgebra 𝓘(ℝ, E₀) L)]
    [ChartedSpace Eᵦ (B.subgroupOf L)] [LieGroup 𝓘(ℝ, Eᵦ) ∞ (B.subgroupOf L)]
    [ChartedSpace Eₖ (K.subgroupOf L)] [LieGroup 𝓘(ℝ, Eₖ) ∞ (K.subgroupOf L)]
    [CompactSpace (K.subgroupOf L)] [Finite ↥(B.subgroupOf L ⊓ K.subgroupOf L)]
    [ChartedSpace E_A (C.preimage K)] [LieGroup 𝓘(ℝ, E_A) ∞ (C.preimage K)]
    [∀ i, ChartedSpace (E' i) (H i)] [∀ i, LieGroup 𝓘(ℝ, E' i) ∞ (H i)]
    [∀ i, ChartedSpace (Eᵦ' i) (Bbase[i])] [∀ i, LieGroup 𝓘(ℝ, Eᵦ' i) ∞ (Bbase[i])]
    [∀ i, ChartedSpace (Eₖ' i) (Kbase[i])] [∀ i, LieGroup 𝓘(ℝ, Eₖ' i) ∞ (Kbase[i])]
    [∀ i, CompactSpace (Kbase[i])] [∀ i, Finite ↥(Bbase[i] ⊓ Kbase[i])]
    [∀ i, DiscreteTopology ↥(Bbase[i] ⊓ Kbase[i])]
    [∀ i, ConnectedSpace (H i)] [∀ i, Finite (g i).ker]
    [SimplyConnectedSpace (H none)] [LocallyPathConnectedSpace (H none)] [IsMulTorsionFree (H none)]
    (r_L : L →* EndAˣ) (hr_L : ContMDiff 𝓘(ℝ, E₀) 𝓘(ℝ, EndA) ∞ r_L)
    (hri_L : Function.Injective r_L)
    (j : ι ≃ {I : LieIdeal ℝ (derivedSeries ℝ (GroupLieAlgebra 𝓘(ℝ, E₀) L) 1) // IsAtom I})
    (hg : ∀ i, ContMDiff 𝓘(ℝ, E' i) 𝓘(ℝ, E₀) ∞ (g i))
    (hgZ : Function.Injective (g none))
    (a_L : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E₀) L)) [a_L.IsCartanSubalgebra]
    (a_H : ∀ i, LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E' i) (H i)))
    [∀ i, (a_H i).IsCartanSubalgebra]
    (ha_L : ∀ X ∈ a_L, ∀ Y ∈ a_L, ⁅X, Y⁆ = 0)
    (ha_H : ∀ i, a_H i ≤ a_L.comap (homLieHom (g i) (hg i)))
    (hdi : ∀ i, Function.Injective (homLieHom (g i) (hg i)))
    (hV : ∀ i, (homLieHom (g i) (hg i)).toLinearMap.range =
      i.elim (center ℝ (GroupLieAlgebra 𝓘(ℝ, E₀) L)).toSubmodule
        (fun k ↦ (j k).val.toSubmodule.map
          (derivedSeries ℝ (GroupLieAlgebra 𝓘(ℝ, E₀) L) 1).incl.toLinearMap))
    (hfin_H : ∀ i : ι, Finite (Subgroup.center (H (some i))))
    (hcent_H : ∀ i : ι, Subgroup.center (H (some i)) ≤ Kbase[some i])
    (hM_L : B.subgroupOf L ⊓ K.subgroupOf L = Subgroup.centralizer
      (exponentialSubgroup (M := 𝓘(ℝ, E₀)) a_L.toSubmodule : Set L) ⊓ K.subgroupOf L)
    (hM_H : ∀ i : ι, Bbase[some i] ⊓ Kbase[some i] = Subgroup.centralizer
      (exponentialSubgroup (M := 𝓘(ℝ, E' (some i))) (a_H (some i)).toSubmodule :
        Set (H (some i))) ⊓ Kbase[some i])
    (hBS_base : ∀ g : L, ∃ b : B.subgroupOf L,
      ∃ s : Subgroup.connectedComponentOfOne L, (b : L) * (s : L) = g)
    (m_L : B.subgroupOf L →* ↥(B.subgroupOf L ⊓ K.subgroupOf L))
    [SimplyConnectedSpace m_L.ker] [LocallyPathConnectedSpace m_L.ker]
    (hm_L : Continuous m_L) (hret_L : ∀ z, m_L (Subgroup.inclusion inf_le_left z) = z)
    (b_L : L → B.subgroupOf L) (k_L : L → K.subgroupOf L)
    (hb_L : ContMDiff 𝓘(ℝ, E₀) 𝓘(ℝ, Eᵦ) ∞ b_L)
    (hk_L : ContMDiff 𝓘(ℝ, E₀) 𝓘(ℝ, Eₖ) ∞ k_L)
    (hBK_L : ∀ g : L, (b_L g : L) * (k_L g : L) = g ∧ m_L (b_L g) = 1)
    (m_H : ∀ i, Bbase[i] →* ↥(Bbase[i] ⊓ Kbase[i]))
    [∀ i, SimplyConnectedSpace (m_H i).ker] [∀ i, LocallyPathConnectedSpace (m_H i).ker]
    (hm_H : ∀ i, Continuous (m_H i))
    (hret_H : ∀ i x, m_H i (Subgroup.inclusion inf_le_left x) = x)
    (b_H : ∀ i, H i → Bbase[i]) (k_H : ∀ i, H i → Kbase[i])
    (hb_H : ∀ i, ContMDiff 𝓘(ℝ, E' i) 𝓘(ℝ, Eᵦ' i) ∞ (b_H i))
    (hk_H : ∀ i, ContMDiff 𝓘(ℝ, E' i) 𝓘(ℝ, Eₖ' i) ∞ (k_H i))
    (hBK_H : ∀ i (x : H i), (b_H i x : H i) * (k_H i x : H i) = x ∧ m_H i (b_H i x) = 1)
    (ℓA : B →* Multiplicative A₀) (ℓH : ∀ i, B.comap (f i) →* Multiplicative (A i))
    (r₀ : Finset (A₀ →ₗ[ℝ] ℝ)) (r : ∀ i, Finset (A i →ₗ[ℝ] ℝ))
    (ν : A₀ →ₗ[ℝ] ℂ) (d : ∀ i, A i →L[ℝ] A₀)
    {V_A W_A : Type*} {V_H W_H : ι → Type*}
    [AddCommGroup V_A] [Module ℝ V_A]
    [AddCommGroup W_A] [Module ℝ W_A]
    [∀ i, AddCommGroup (V_H i)] [∀ i, Module ℝ (V_H i)]
    [∀ i, AddCommGroup (W_H i)] [∀ i, Module ℝ (W_H i)]
    (P_A : RootPairing J ℝ V_A W_A)
    (P_H : ∀ i : ι, RootPairing (I (some i)) ℝ (V_H i) (W_H i))
    (c_A : W_A ≃ₗ[ℝ] A₀) (c_H : ∀ i, W_H i ≃ₗ[ℝ] A (some i))
    [∀ i : ι, Finite (I (some i))]
    [∀ i, (P_H i).IsCrystallographic] [∀ i, (P_H i).IsReduced] [∀ i, (P_H i).IsRootSystem]
    [IsEmpty (I none)]
    (Δ_H : ∀ i, (P_H i).Base)
    (p_H : ∀ i : ι, I (some i) → RealSL 2 →* H (some i))
    (p_A : J → RealSL 2 →* G)
    (rootMap : ∀ i, (Δ_H i).support → J)
    (hrootMap : ∀ i a, (ν (c_A (P_A.coroot (rootMap i a)))).im = 0)
    (hcoroot : ∀ i (a : (Δ_H i).support),
      d (some i) (c_H i ((P_H i).coroot a)) = c_A (P_A.coroot (rootMap i a)))
    (hSL₂ : ∀ i (a : (Δ_H i).support), (f (some i)).comp (p_H i a) = p_A (rootMap i a))
    (hC : IsTopologicalDoubleCover C)
    (hlogH : ∀ i (b : B.comap (f i)), d i (ℓH i b).toAdd = (ℓA ((f i).subgroupComap B b)).toAdd)
    (hd : ∀ i : ι, Function.Injective (d (some i)))
    (κ : Representation ℂ (C.preimage K) U)
    (hκ : letI := complexModuleReal U; letI := complexModuleScalarTower U
      IsSmoothFiniteRepresentation (I := 𝓘(ℝ, E_A)) inferInstance κ)
    (hgenκ : (preimageCover C K).IsGenuine κ)
    (hirrκ : IsIrreducible (κ.comp ((C.preimage B).comap (C.preimage K).subtype).subtype))
    (hRot : ∀ i : ι,
      ∃ (γ : I (some i) → ℝ → Kᵣ[some i])
        (endR : I (some i) → ↥(Mᵣ[some i])),
        (∀ a, Continuous (γ a)) ∧
        (∀ a, γ a 0 = 1) ∧
        (∀ a s t, γ a (s + t) = γ a s * γ a t) ∧
        (∀ a, γ a (4 * Real.pi) = 1) ∧
        Subgroup.closure (Set.range fun z : I (some i) × ℝ ↦ γ z.1 z.2) = ⊤ ∧
        (∀ a t, s[some i] (γ a t) = p_H i a (sl2Rotation t)) ∧
        (∀ a, Subgroup.inclusion (show Mᵣ[some i] ≤ Kᵣ[some i] from inf_le_right)
          (endR a) = γ a Real.pi) ∧
        (∀ a b, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ t : ℝ,
          γ b (Real.pi / 2) * γ a t * (γ b (Real.pi / 2))⁻¹ =
            γ ((P_H i).reflectionPerm b a) (ε * t)) ∧
        Subgroup.closure (Set.range fun a ↦ p_H i a (-1)) = Bbase[some i] ⊓ Kbase[some i])
    (ξ_all : J → ℝ → C.preimage K)
    (hξmem : ∀ (a : {a : J // (ν (c_A (P_A.coroot a))).im = 0}) t,
      C.proj (ξ_all a.val t) ∈ L)
    (hcξ_all : ∀ a, Continuous (ξ_all a))
    (hξ_all₀ : ∀ a, ξ_all a 0 = 1)
    (hξ_all_mul : ∀ a t z, ξ_all a (t + z) = ξ_all a t * ξ_all a z)
    (hξ_all_neg : ∀ a t, ξ_all a (-t) = (ξ_all a t)⁻¹)
    (hξproj : ∀ a t, C.proj (ξ_all a t) = p_A a (sl2Rotation t))
    (hquarter_A : ∀ a b, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ t : ℝ,
      ξ_all b (Real.pi / 2) * ξ_all a t * (ξ_all b (Real.pi / 2))⁻¹ =
        ξ_all (P_A.reflectionPerm b a) (ε * t))
    (hκlevel_A : letI := complexModuleReal U; letI := complexModuleScalarTower U
      HasRepresentationLevelAtMost inferInstance κ hκ
        (fun j ↦ rootCompactGenerator (I := 𝓘(ℝ, E_A)) (ξ_all j) (hξ_all₀ j)) (1 / 2))
    (hκend_A : ∀ j, ¬ Module.End.HasEigenvalue (κ (ξ_all j Real.pi)) (-1))
    (hBZ_base : Bbase[none] = ⊤) (hKZ_base : Kbase[none] = ⊥) (hrZ : r none = ∅)
    (Z : Submodule ℝ A₀) (hdZ : (d none).toLinearMap.range = Z)
    (hsq : ∀ (i : ι) (x : ↥(B.comap (f (some i)) ⊓ K.comap (f (some i)))), x ^ 2 = 1)
    (hlift : ∀ (i : ι) (x : C.preimage (B ⊓ K)), ∃ a : H (some i) ≃ₜ* H (some i), ∀ y,
      f (some i) (a y) = C.proj (x : X) * f (some i) y * (C.proj (x : X))⁻¹)
    (hξconj_A : ∀ (x : C.preimage (B ⊓ K)) j,
      (∀ t, (C.proj (x : X))⁻¹ * C.proj (ξ_all j t) * C.proj (x : X) = C.proj (ξ_all j t)) ∨
        (∀ t, (C.proj (x : X))⁻¹ * C.proj (ξ_all j t) * C.proj (x : X) = C.proj (ξ_all j (-t)))) :
    let p_L := C.proj.subgroupComap L
    let hL := preimage_proj_isCoveringMap C L hC
    let cG₀ : ChartedSpace E₀ G₀ := localHomeomorphPullbackChartedSpace hL.isLocalHomeomorph
    let cB₀ : ChartedSpace Eᵦ B₀ :=
      localHomeomorphPullbackChartedSpace
        ((hL.restrictPreimage (B.subgroupOf L : Set L)).isLocalHomeomorph)
    let cK₀ : ChartedSpace Eₖ K₀ :=
      localHomeomorphPullbackChartedSpace
        ((hL.restrictPreimage (K.subgroupOf L : Set L)).isLocalHomeomorph)
    letI := cG₀
    letI := cB₀
    letI := cK₀
    let lG₀ : LieGroup 𝓘(ℝ, E₀) ∞ G₀ :=
      localHomeomorphPullback_lieGroup p_L hL.isLocalHomeomorph
    letI := lG₀
    let jF (i : ι) : ↥(MF[some i]) →* C.preimage (B ⊓ K) :=
      doubleCoverPullbackPreimageToAmbient C (f (some i)) (B ⊓ K)
    let ρ := κ.comp i₀A
    let κ₀ := κ.comp k₀A
    let ρ₀ := κ₀.comp (Subgroup.inclusion (show B₀ ⊓ K₀ ≤ K₀ from inf_le_right))
    let ℓ₀ : B₀ →* Multiplicative A₀ := ℓA.comp ((C.proj.comp (G₀).subtype).subgroupComap B)
    let ℓ (i : Option ι) : Bᵣ[i] →* Multiplicative (A i) :=
      (ℓH i).comp ((s[i]).subgroupComap (B.comap (f i)))
    let ℓF (i : ι) : BF[some i] →* Multiplicative (A (some i)) :=
      (ℓH (some i)).comp ((D[some i]).proj.subgroupComap (B.comap (f (some i))))
    let kRA (i : Option ι) : Kᵣ[i] →* C.preimage K :=
      (doubleCoverPullbackPreimageToAmbient C (f i) K).comp
        ((R[i]).subtype.subgroupComap (KF[i]))
    let ℓ_L := ℓA.comp (L.subtype.subgroupComap B)
    let D_L := mfderiv 𝓘(ℝ, Eᵦ) 𝓘(ℝ, A₀) (fun b : B.subgroupOf L ↦ (ℓ_L b).toAdd) 1
    let 𝔟_L := GroupLieAlgebra 𝓘(ℝ, Eᵦ) (B.subgroupOf L)
    let Dbase i := mfderiv 𝓘(ℝ, Eᵦ' i) 𝓘(ℝ, A i) (fun b : Bbase[i] ↦ (ℓH i b).toAdd) 1
    let 𝔟base i := GroupLieAlgebra 𝓘(ℝ, Eᵦ' i) (Bbase[i])
    ContMDiff 𝓘(ℝ, Eᵦ) 𝓘(ℝ, A₀) ∞ (fun b : B.subgroupOf L ↦ (ℓ_L b).toAdd) →
    Function.Surjective D_L →
    (∀ i, ContMDiff 𝓘(ℝ, Eᵦ' i) 𝓘(ℝ, A i) ∞ (fun b : Bbase[i] ↦ (ℓH i b).toAdd)) →
    (∀ i, Function.Surjective (Dbase i)) →
    (∀ X : 𝔟_L, (∑ α ∈ r₀, α) (D_L X) = LinearMap.trace ℝ 𝔟_L (LieAlgebra.ad ℝ 𝔟_L X)) →
    (∀ i (X : 𝔟base i), (∑ α ∈ r i, α) (Dbase i X) =
      LinearMap.trace ℝ (𝔟base i) (LieAlgebra.ad ℝ (𝔟base i) X)) →
    (∀ (i : ι) (a : A (some i)), (ν (d (some i) a)).im = 0) ∧
    ∃ m₀ : B₀ →* ↥(B₀ ⊓ K₀),
    Continuous m₀ ∧
    (∀ x, m₀ (Subgroup.inclusion inf_le_left x) = x) ∧
    (p_L.subgroupComap (B.subgroupOf L ⊓ K.subgroupOf L)).comp m₀ =
      m_L.comp (p_L.subgroupComap (B.subgroupOf L)) ∧
    ∃ product : OriginalLeviCoveringProduct C B K L f,
    (∃ T : ∀ i, Subrepresentation (ρ.comp (jF i)), ∀ i, IsIrreducible (T i).toRepresentation) ∧
    ∀ (T : ∀ i, Subrepresentation (ρ.comp (jF i))),
    let σ (i : ι) := (T i).toRepresentation
    (∀ i, IsIrreducible (σ i)) →
    ∃ (mF : ∀ i : ι, BF[some i] →* ↥(MF[some i]))
      (η : ∀ i : ι, Representation ℂ (KF[some i]) (T i).toSubmodule),
      (∀ i, Continuous (mF i)) ∧
      (∀ i, ConnectedSpace (mF i).ker) ∧
      (∀ i, (mF i).comp (Subgroup.inclusion inf_le_left) = MonoidHom.id (MF[some i])) ∧
      (∀ i, ((D[some i]).proj.subgroupComap (Bbase[some i] ⊓ Kbase[some i])).comp (mF i) =
        (m_H (some i)).comp ((D[some i]).proj.subgroupComap (Bbase[some i]))) ∧
      (∀ i, (η i).comp (Subgroup.inclusion (show MF[some i] ≤ KF[some i] from inf_le_right)) = σ i) ∧
      let factorTest (i : ι) : Prop :=
        let hP := (product.full_projection_covering i).isLocalHomeomorph
        letI : ChartedSpace (E' (some i)) (P[some i]) :=
          localHomeomorphPullbackChartedSpace (V := E' (some i)) hP
        letI : LieGroup 𝓘(ℝ, E' (some i)) ∞ (P[some i]) :=
          localHomeomorphPullback_lieGroup (V := E' (some i)) (D[some i]).proj hP
        let νᵢ := ν.comp (d (some i)).toLinearMap
        let Q := normalizedPrincipalSeries 𝓘(ℝ, E' (some i)) (BF[some i]) (KF[some i])
          (mF i) (ℓF i) (σ i) (r (some i)) νᵢ
        let : AddCommGroup Q.toSubmodule := Submodule.addCommGroup (R := ℂ) Q.toSubmodule
        IsUnitarizableDistinguishedConstituent (L := GroupLieAlgebra 𝓘(ℝ, E' (some i)) (P[some i])) Q.toRepresentation
          (normalizedPrincipalSeriesLieAction 𝓘(ℝ, E' (some i)) (BF[some i]) (KF[some i])
            (mF i) (ℓF i) (σ i) (r (some i)) νᵢ) (η i)
      (∀ i, ConnectedSpace (P[some i]) →
        OriginalLeviFullCompactData (EK := Eₖ' (some i)) (D[some i]) (Bbase[some i]) (Kbase[some i])
          (fun α t ↦ p_H i α (sl2Rotation t)) (σ i) (η i)) ∧
      (∀ i, (∃ s : H (some i) →* P[some i],
          Continuous s ∧ (D[some i]).proj.comp s = MonoidHom.id (H (some i))) →
        (factorTest i ↔ SphericalPrincipalSeriesUnitarizable (F := E' (some i)) (Bbase[some i])
          (Kbase[some i]) (m_H (some i)) (ℓH (some i)) (r (some i))
          (ν.comp (d (some i)).toLinearMap))) ∧
      (let P₀ := normalizedPrincipalSeries 𝓘(ℝ, E₀) B₀ K₀ m₀ ℓ₀ ρ₀ r₀ ν
      let : AddCommGroup P₀.toSubmodule := Submodule.addCommGroup (R := ℂ) P₀.toSubmodule
      IsUnitarizableDistinguishedConstituent (L := GroupLieAlgebra 𝓘(ℝ, E₀) G₀) P₀.toRepresentation
        (normalizedPrincipalSeriesLieAction 𝓘(ℝ, E₀) B₀ K₀ m₀ ℓ₀ ρ₀ r₀ ν) κ₀ ↔
      (∀ X : Z, (ν (X : A₀)).re = 0) ∧ ∀ i, factorTest i) := by
  classical
  intro p_L hL cG₀ cB₀ cK₀ lG₀ jF ρ κ₀ ρ₀ ℓ₀ ℓ ℓF kRA ℓ_L D_L 𝔟_L Dbase 𝔟base
    hℓ_L hsurj_L hℓbase hsurjBase htrace_L htraceBase
  let : ChartedSpace E₀ G₀ := cG₀
  let : ChartedSpace Eᵦ B₀ := cB₀
  let : ChartedSpace Eₖ K₀ := cK₀
  let : LieGroup 𝓘(ℝ, E₀) ∞ G₀ := lG₀
  letI hFiniteKer : Finite p_L.ker := proj_ker_finite (preimageCover C L)
  let : DiscreteTopology ↥(B.subgroupOf L ⊓ K.subgroupOf L) := Finite.instDiscreteTopology
  have hInducing := originalLeviFactor_inducing_on_projection
      (G := ↥L) (Q := ↥G₀) (E := E₀) (J := Eᵦ) (W := Eₖ)
      p_L hL (preimage_proj_surjective C L) (p_finite := hFiniteKer)
      (B.subgroupOf L) (K.subgroupOf L) m_L hm_L hret_L b_L k_L hb_L hk_L hBK_L
  dsimp only at hInducing
  obtain ⟨_, lB₀, lK₀, hcompact₀, hfinite₀, _, m₀, b₀, k₀, hm₀, hret₀', hproj₀,
    hsimply₀, hpath₀, hb₀, hk₀, hBK₀⟩ := hInducing
  let : LieGroup 𝓘(ℝ, Eᵦ) ∞ B₀ := lB₀
  let : LieGroup 𝓘(ℝ, Eₖ) ∞ K₀ := lK₀
  let : ChartedSpace Eₖ ↥((C.preimage K).comap (C.preimage L).subtype) := cK₀
  let : LieGroup 𝓘(ℝ, Eₖ) ∞ ↥((C.preimage K).comap (C.preimage L).subtype) := lK₀
  let : CompactSpace K₀ := hcompact₀
  let : Finite ↥(B₀ ⊓ K₀) := hfinite₀
  let := hsimply₀
  let := hpath₀
  let : DiscreteTopology ↥(B₀ ⊓ K₀) := Finite.instDiscreteTopology
  have hret₀ (z : ↥(B₀ ⊓ K₀)) : m₀ (Subgroup.inclusion inf_le_left z) = z :=
    DFunLike.congr_fun hret₀' z
  have hfin (i : Option ι) (hi : i ≠ none) : Finite (Subgroup.center (H i)) := by
    cases i with
    | none => exact (hi rfl).elim
    | some i => exact hfin_H i
  have hcent (i : Option ι) (hi : i ≠ none) : Subgroup.center (H i) ≤ Kbase[i] := by
    cases i with
    | none => exact (hi rfl).elim
    | some i => exact hcent_H i
  have hMH (i : Option ι) : Bbase[i] ⊓ Kbase[i] = Subgroup.centralizer
      (exponentialSubgroup (M := 𝓘(ℝ, E' i)) (a_H i).toSubmodule : Set (H i)) ⊓ Kbase[i] := by
    cases i with
    | none => rw [hKZ_base, inf_bot_eq, inf_bot_eq]
    | some i => exact hM_H i
  obtain ⟨product⟩ :=
    exists_originalLeviCoveringProduct C hC B K L r_L hr_L hri_L j g hg hgZ a_L a_H ha_L ha_H
      m₀ (m_simplyConnected := hsimply₀) (m_locallyPathConnected := hpath₀)
      hm₀ hret₀ m_H b_H k_H hBK_H hfin hcent hM_L hMH hdi hV
  obtain ⟨hℓ₀, _, htrace⟩ :=
    originalCoveringLeviBorel_normalization C B L hC ℓA r₀ hℓ_L hsurj_L htrace_L
  have hreal (i : ι) (x : A (some i)) : (ν (d (some i) x)).im = 0 := by
    let b := (Δ_H i).toCoweightBasis.map (c_H i)
    have hz : Complex.imLm.comp (ν.comp (d (some i)).toLinearMap) = 0 := by
      apply b.ext
      intro a
      change (ν (d (some i) (b a))).im = 0
      rw [show b a = c_H i ((P_H i).coroot a) from by
        simp only [b, Module.Basis.map_apply, RootPairing.Base.toCoweightBasis_apply], hcoroot]
      exact hrootMap i a
    exact DFunLike.congr_fun hz x
  let Mκ := (C.preimage B).comap (C.preimage K).subtype
  let ρK : Representation ℂ Mκ U := κ.comp Mκ.subtype
  let : IsSimpleModule ℂ[Mκ] ρK.asModule :=
    (irreducible_iff_isSimpleModule_asModule ρK).mp hirrκ
  let : Nontrivial ρK.asModule := IsSimpleModule.nontrivial ℂ[Mκ] ρK.asModule
  let : Nontrivial U := ρK.asModuleEquiv.symm.toEquiv.nontrivial
  have hexists : ∃ T : ∀ i, Subrepresentation (ρ.comp (jF i)), ∀ i, IsIrreducible (T i).toRepresentation := by
    have hT (i : ι) := exists_irreducible_subrepresentation_of_finite (ρ.comp (jF i))
    choose T hσ using hT
    exact ⟨T, hσ⟩
  refine ⟨hreal, m₀, hm₀, hret₀, hproj₀, product, hexists, ?_⟩
  intro T σ hσ
  have hσemb (i : ι) : ∃ e : IntertwiningMap (σ i) (ρ.comp (jF i)), Function.Injective e := by
    let e : IntertwiningMap (σ i) (ρ.comp (jF i)) :=
      ⟨(T i).toSubmodule.subtype, fun _ ↦ by ext; rfl⟩
    exact ⟨e, Subtype.val_injective⟩
  have hBZ : Bᵣ[none] = ⊤ := by
    change (Bbase[none]).comap (s[none]) = ⊤
    rw [hBZ_base, Subgroup.comap_top]
  have hKZ : Kᵣ[none] = ⊥ := by
    change (Kbase[none]).comap (s[none]) = ⊥
    rw [hKZ_base, MonoidHom.comap_bot]
    exact MonoidHom.ker_eq_bot _ product.center_projection_bijective.1
  choose γ_H end_H hc_H hzero_H hmul_H hper_H hgen_H hγproj hhalf_H hquarter_H hEndGen_H using hRot
  let γ (i : Option ι) : I i → ℝ → Kᵣ[i] := by
    cases i with
    | none => exact fun a ↦ isEmptyElim a
    | some i => exact γ_H i
  let endR (i : Option ι) : I i → ↥(Mᵣ[i]) := by
    cases i with
    | none => exact fun a ↦ isEmptyElim a
    | some i => exact end_H i
  have hcγ (i : Option ι) (a : I i) : Continuous (γ i a) := by
    cases i with
    | none => exact isEmptyElim a
    | some i => exact hc_H i a
  have hγ₀ (i : Option ι) (a : I i) : γ i a 0 = 1 := by
    cases i with
    | none => exact isEmptyElim a
    | some i => exact hzero_H i a
  have hγmul (i : Option ι) (a : I i) (s t : ℝ) : γ i a (s + t) = γ i a s * γ i a t := by
    cases i with
    | none => exact isEmptyElim a
    | some i => exact hmul_H i a s t
  have hγper (i : Option ι) (a : I i) : γ i a (4 * Real.pi) = 1 := by
    cases i with
    | none => exact isEmptyElim a
    | some i => exact hper_H i a
  have hγgen (i : Option ι) : Subgroup.closure (Set.range fun z : I i × ℝ ↦ γ i z.1 z.2) = ⊤ := by
    cases i with
    | none =>
      apply top_unique
      intro x _
      have hx : x = 1 := Subtype.ext (Subgroup.mem_bot.mp (hKZ ▸ x.property))
      rw [hx]
      exact Subgroup.one_mem _
    | some i => exact hgen_H i
  have hend (i : Option ι) (a : I i) :
      Subgroup.inclusion (show Mᵣ[i] ≤ Kᵣ[i] from inf_le_right) (endR i a) = γ i a Real.pi := by
    cases i with
    | none => exact isEmptyElim a
    | some i => exact hhalf_H i a
  have hgenEnd (i : ι) (hinj : Function.Injective (s[some i])) :
      Subgroup.closure (Set.range (endR (some i))) = ⊤ := by
    let q := (s[some i]).comp (Mᵣ[some i]).subtype
    have hqi : Function.Injective q := hinj.comp (Mᵣ[some i]).subtype_injective
    have hq (a : I (some i)) : q (endR (some i) a) = p_H i a (-1) := by
      change s[some i] ((endR (some i) a : Mᵣ[some i]) : R[some i]) = _
      have ha := congrArg (fun x : Kᵣ[some i] ↦ s[some i] (x : R[some i])) (hend (some i) a)
      exact ha.trans ((hγproj i a Real.pi).trans (congrArg (p_H i a) sl2Rotation_pi))
    have hmapped : (Subgroup.closure (Set.range (endR (some i)))).map q =
        Bbase[some i] ⊓ Kbase[some i] := by
      rw [MonoidHom.map_closure, ← Set.range_comp]
      exact (congrArg (fun ff : I (some i) → H (some i) ↦ Subgroup.closure (Set.range ff))
        (funext hq)).trans (hEndGen_H i)
    apply top_unique
    intro x _
    have hx : q x ∈ Bbase[some i] ⊓ Kbase[some i] := x.property
    rw [← hmapped] at hx
    obtain ⟨y, hy, h⟩ := Subgroup.mem_map.mp hx
    exact hqi h ▸ hy
  have liftedR (i : Option ι) := by
    exact originalLeviFactor_inducing_on_projection
      (E := E' i) (J := Eᵦ' i) (W := Eₖ' i) (s[i]) (product.projection_covering i)
      (product.projection_surjective i) (p_finite := product.projection_finite_kernel i)
      (Bbase[i]) (Kbase[i]) (m_H i)
      (hm_H i) (hret_H i) (b_H i) (k_H i) (hb_H i) (hk_H i) (hBK_H i)
  have liftedF (i : ι) := by
    exact originalLeviFactor_inducing_on_projection
      (E := E' (some i)) (J := Eᵦ' (some i)) (W := Eₖ' (some i)) (D[some i]).proj
      (product.full_projection_covering i) (D[some i]).surjective
      (p_finite := proj_ker_finite (D[some i])) (Bbase[some i])
      (Kbase[some i]) (m_H (some i)) (hm_H (some i)) (hret_H (some i))
      (b_H (some i)) (k_H (some i)) (hb_H (some i)) (hk_H (some i)) (hBK_H (some i))
  let (i : Option ι) : ChartedSpace (E' i) (R[i]) :=
    localHomeomorphPullbackChartedSpace (V := E' i) (product.projection_covering i).isLocalHomeomorph
  let (i : Option ι) : ChartedSpace (Eᵦ' i) (Bᵣ[i]) :=
    localHomeomorphPullbackChartedSpace (V := Eᵦ' i)
      ((product.projection_covering i).restrictPreimage (Bbase[i] : Set (H i))).isLocalHomeomorph
  let (i : Option ι) : ChartedSpace (Eₖ' i) (Kᵣ[i]) :=
    localHomeomorphPullbackChartedSpace (V := Eₖ' i)
      ((product.projection_covering i).restrictPreimage (Kbase[i] : Set (H i))).isLocalHomeomorph
  let (i : Option ι) : LieGroup 𝓘(ℝ, E' i) ∞ (R[i]) := (liftedR i).1
  let (i : Option ι) : LieGroup 𝓘(ℝ, Eᵦ' i) ∞ (Bᵣ[i]) := (liftedR i).2.1
  let (i : Option ι) : LieGroup 𝓘(ℝ, Eₖ' i) ∞ (Kᵣ[i]) := (liftedR i).2.2.1
  let (i : Option ι) : CompactSpace (Kᵣ[i]) := (liftedR i).2.2.2.1
  let (i : Option ι) : Finite ↥(Mᵣ[i]) := (liftedR i).2.2.2.2.1
  have hqB (i : Option ι) := (liftedR i).2.2.2.2.2.1
  choose m bR kR hm hretR _ hsimplyR _ hbR hkR hBKR using
    (fun i : Option ι ↦ (liftedR i).2.2.2.2.2.2)
  let (i : Option ι) : ConnectedSpace (m i).ker := by
    let : SimplyConnectedSpace (m i).ker := hsimplyR i
    infer_instance
  let (i : ι) : ChartedSpace (E' (some i)) (P[some i]) :=
    localHomeomorphPullbackChartedSpace (V := E' (some i))
      (product.full_projection_covering i).isLocalHomeomorph
  let cBF (i : ι) : ChartedSpace (Eᵦ' (some i)) (BF[some i]) :=
    localHomeomorphPullbackChartedSpace (V := Eᵦ' (some i))
      ((product.full_projection_covering i).restrictPreimage (Bbase[some i] : Set (H (some i)))).isLocalHomeomorph
  letI := cBF
  let (i : ι) : ChartedSpace (Eᵦ' (some i)) ↥((Bbase[some i]).comap (D[some i]).proj) :=
    cBF i
  let (i : ι) : ChartedSpace (Eₖ' (some i)) (KF[some i]) :=
    localHomeomorphPullbackChartedSpace (V := Eₖ' (some i))
      ((product.full_projection_covering i).restrictPreimage (Kbase[some i] : Set (H (some i)))).isLocalHomeomorph
  let (i : ι) : LieGroup 𝓘(ℝ, E' (some i)) ∞ (P[some i]) :=
    localHomeomorphPullback_lieGroup (V := E' (some i)) (D[some i]).proj
      (product.full_projection_covering i).isLocalHomeomorph
  let (i : ι) : LieGroup 𝓘(ℝ, Eᵦ' (some i)) ∞ (BF[some i]) := (liftedF i).2.1
  let (i : ι) : LieGroup 𝓘(ℝ, Eₖ' (some i)) ∞ (KF[some i]) := (liftedF i).2.2.1
  let (i : ι) : CompactSpace (KF[some i]) := (liftedF i).2.2.2.1
  let (i : ι) : Finite ↥(MF[some i]) := (liftedF i).2.2.2.2.1
  let (i : ι) : Finite ↥((D[some i]).preimage (Bbase[some i] ⊓ Kbase[some i])) :=
    (liftedF i).2.2.2.2.1
  have hqBF (i : ι) := (liftedF i).2.2.2.2.2.1
  choose mF bF kF hmF hretF hprojF hsimplyF _ hbF hkF hBKF using
    (fun i : ι ↦ (liftedF i).2.2.2.2.2.2)
  let hConnF (i : ι) : ConnectedSpace (mF i).ker := by
    let : SimplyConnectedSpace (mF i).ker := hsimplyF i
    infer_instance
  letI := hConnF
  have hsγ (i : Option ι) (a : I i) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Eₖ' i) ∞ (γ i a) :=
    originalLevi_contMDiff_of_oneParameter (γ i a) (hcγ i a) (hγ₀ i a) (hγmul i a)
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
      (C.proj.subgroupComap L) product.levi_covering (B.subgroupOf L) hBS_base
  let : CompleteSpace Eₖ := FiniteDimensional.complete ℝ Eₖ
  let : CompleteSpace E_A := FiniteDimensional.complete ℝ E_A
  have hK₀ : ContMDiff 𝓘(ℝ, Eₖ) 𝓘(ℝ, E₀) ∞ (K₀).subtype :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom (K₀).subtype continuous_subtype_val
  have hK_A : ContMDiff 𝓘(ℝ, Eₖ) 𝓘(ℝ, E_A) ∞ (fun x : K₀ ↦ k₀A x) :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom (k₀A)
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
  let pK := factorProductSubgroupMap S₀ K₀ p (fun i ↦ Kᵣ[i]) hK
  let : Module ℝ U := complexModuleReal U
  let : IsScalarTower ℝ ℂ U := complexModuleScalarTower U
  have hℓ (i : Option ι) : ContMDiff 𝓘(ℝ, Eᵦ' i) 𝓘(ℝ, A i) ∞
      (fun b : Bᵣ[i] ↦ (ℓ i b).toAdd) :=
    (hℓbase i).comp (hqB i).contMDiff
  have hℓF (i : ι) : ContMDiff 𝓘(ℝ, Eᵦ' (some i)) 𝓘(ℝ, A (some i)) ∞
      (fun b : BF[some i] ↦ (ℓF i b).toAdd) :=
    (hℓbase (some i)).comp (hqBF i).contMDiff
  have hnorm (i : Option ι) := originalLevi_logarithm_pullback
    ((s[i]).subgroupComap (Bbase[i])) (hqB i)
    (ℓH i) (r i) (hℓbase i) (hsurjBase i) (htraceBase i)
  have hℓR (i : Option ι) :
      (ℓ i).comp (Subgroup.inclusion (show Mᵣ[i] ≤ Bᵣ[i] from inf_le_left)) = 1 :=
    originalLevi_logarithm_trivial_on_finite _
  have hℓM : ℓ₀.comp (Subgroup.inclusion (show B₀ ⊓ K₀ ≤ B₀ from inf_le_left)) = 1 :=
    originalLevi_logarithm_trivial_on_finite _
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
  let : IsIrreducible κ₀ := (genuine_and_inducing_irreducible_of_levi_restriction C B K L hM κ hgenκ hirrκ).2.1
  let eM : ↥(B₀ ⊓ K₀) ≃* C.preimage (B ⊓ K) :=
    Subgroup.subgroupOfEquivOfLe (show C.preimage (B ⊓ K) ≤ G₀ from Subgroup.comap_mono hM)
  have hirrρ₀ : IsIrreducible ρ₀ :=
    (irreducible_comp_surjective_iff eM.toMonoidHom eM.surjective ρ).mpr hirrρ
  let J_L := {a : J // (ν (c_A (P_A.coroot a))).im = 0}
  let ξ (a : J_L) (t : ℝ) : K₀ :=
    ⟨⟨(ξ_all a.val t : X), hξmem a t⟩, (ξ_all a.val t).property⟩
  have hξagree (a : J_L) (t : ℝ) : k₀A (ξ a t) = ξ_all a.val t := rfl
  have hk₀Ai : Function.Injective (k₀A) := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : C.preimage K ↦ (z : X)) h
  have hξ₀ (a : J_L) : ξ a 0 = 1 :=
    hk₀Ai ((hξagree a 0).trans ((hξ_all₀ a.val).trans (k₀A).map_one.symm))
  have hξmul (a : J_L) (s t : ℝ) : ξ a (s + t) = ξ a s * ξ a t := by
    apply hk₀Ai
    simpa only [map_mul, hξagree] using hξ_all_mul a.val s t
  have hξneg (a : J_L) (t : ℝ) : ξ a (-t) = (ξ a t)⁻¹ := by
    apply hk₀Ai
    simpa only [map_inv, hξagree] using hξ_all_neg a.val t
  have hcξ (a : J_L) : Continuous (ξ a) :=
    ((continuous_subtype_val.comp (hcξ_all a.val)).subtype_mk _).subtype_mk _
  have hsξ (a : J_L) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Eₖ) ∞ (ξ a) :=
    originalLevi_contMDiff_of_oneParameter (ξ a) (hcξ a) (hξ₀ a) (hξmul a)
  let ξA (j : J_L) (t : ℝ) := k₀A (ξ j t)
  have hsξA (j : J_L) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E_A) ∞ (ξA j) := hK_A.comp (hsξ j)
  have hξA₀ (j : J_L) : ξA j 0 = 1 := (congrArg k₀A (hξ₀ j)).trans (k₀A).map_one
  have hξAneg (j : J_L) (t : ℝ) : ξA j (-t) = (ξA j t)⁻¹ := by
    simp only [ξA, hξneg, map_inv]
  have hκlevel : HasRepresentationLevelAtMost inferInstance κ hκ
      (fun j ↦ rootCompactGenerator (I := 𝓘(ℝ, E_A)) (ξA j) (hξA₀ j)) (1 / 2) :=
    ⟨hκlevel_A.1, fun j z hz ↦ hκlevel_A.2 j.val z hz⟩
  have hκend (j : J_L) : ¬ Module.End.HasEigenvalue (κ (ξA j Real.pi)) (-1) :=
    hκend_A j.val
  have hmatchA (i : Option ι) (a : I i) : ∃ j : J_L,
      (∀ t, kRA i (γ i a t) = ξA j t) ∨
      (∀ t, kRA i (γ i a t) = ξA j (-t)) := by
    cases i with
    | none => exact isEmptyElim a
    | some i =>
      let S : Set J := {b | (ν (c_A (P_A.coroot b))).im = 0}
      have hS : ∀ a ∈ S, ∀ b ∈ S, P_A.reflectionPerm b a ∈ S :=
        fun a ha b hb ↦
          originalLevi_vanishingCoroots_reflection_closed P_A (ν.comp c_A.toLinearMap) a b ha hb
      obtain ⟨j, hj, h | h⟩ :=
        originalLevi_factorRotations_match_ambient (P_H i) P_A (Δ_H i) C hC (f (some i)) K
          (p_H i) p_A (rootMap i) S (hrootMap i) hS (hSL₂ i) (γ (some i)) ξ_all
          (hcγ (some i)) hcξ_all (hγ₀ (some i)) hξ_all₀ (hγproj i) hξproj hξ_all_neg
          (hquarter_H i) hquarter_A a
      · exact ⟨⟨j, hj⟩, Or.inl fun t ↦ (h t).trans (hξagree ⟨j, hj⟩ t).symm⟩
      · exact ⟨⟨j, hj⟩, Or.inr fun t ↦ (h t).trans (hξagree ⟨j, hj⟩ (-t)).symm⟩
  let hκ₀ := hκ.comp k₀A hK_A
  have hκ₀level := hasRepresentationLevelAtMost_comp_of_restricted_rotations
    inferInstance κ hκ k₀A hK_A id ξA ξ hsξA hsξ hξA₀ hξ₀
    (fun _ _ ↦ rfl) (1 / 2) hκlevel
  let wR (i : Option ι) := (doubleCoverPullbackToTotal C (f i)).comp (R[i]).subtype
  let jRA (i : Option ι) : ↥(Mᵣ[i]) →* C.preimage (B ⊓ K) :=
    (doubleCoverPullbackPreimageToAmbient C (f i) (B ⊓ K)).comp ((R[i]).subtype.subgroupComap (MF[i]))
  have hkP (i : Option ι) (x : Kᵣ[i]) : k₀A (pK (Pi.mulSingle i x)) = kRA i x := by
    apply Subtype.ext
    exact DFunLike.congr_fun
      (originalLevi_compactCoordinate_eq_second_projection C K L S₀ p (fun i ↦ Kᵣ[i])
        u wR hu hcomm hprod hK i) x
  have hmatch (i : Option ι) (a : I i) : ∃ j : J_L,
      (∀ t, pK (Pi.mulSingle i (γ i a t)) = ξ j t) ∨
      (∀ t, pK (Pi.mulSingle i (γ i a t)) = ξ j (-t)) := by
    obtain ⟨j, h | h⟩ := hmatchA i a
    · exact ⟨j, Or.inl fun t ↦ hk₀Ai ((hkP i (γ i a t)).trans (h t))⟩
    · exact ⟨j, Or.inr fun t ↦ hk₀Ai ((hkP i (γ i a t)).trans (h t))⟩
  let qR (i : Option ι) := (f i).comp (s[i])
  have hqR (i : Option ι) (x : R[i]) : qR i x = C.proj (wR i x) :=
    (DFunLike.congr_fun (doubleCoverPullback_commutes C (f i)) (x : P[i])).symm
  have hrot (i : ι) (x : C.preimage (B ⊓ K)) (a : I (some i)) :
      (∀ t, (C.proj (x : X))⁻¹ * qR (some i) (γ (some i) a t) * C.proj (x : X) =
        qR (some i) (γ (some i) a t)) ∨
      (∀ t, (C.proj (x : X))⁻¹ * qR (some i) (γ (some i) a t) * C.proj (x : X) =
        qR (some i) (γ (some i) a (-t))) := by
    have hproj (t : ℝ) : qR (some i) (γ (some i) a t) = C.proj (kRA (some i) (γ (some i) a t)) :=
      hqR (some i) (γ (some i) a t : R[some i])
    obtain ⟨j, h | h⟩ := hmatchA (some i) a
    · have hf (t : ℝ) : qR (some i) (γ (some i) a t) = C.proj (ξA j t) :=
        (hproj t).trans (congrArg (fun z : C.preimage K ↦ C.proj z) (h t))
      rcases hξconj_A x j.val with hconj | hconj
      · exact Or.inl (fun t ↦ by simpa only [hf, ξA, hξagree] using hconj t)
      · exact Or.inr (fun t ↦ by simpa only [hf, ξA, hξagree] using hconj t)
    · have hf (t : ℝ) : qR (some i) (γ (some i) a t) = C.proj (ξA j (-t)) :=
        (hproj t).trans (congrArg (fun z : C.preimage K ↦ C.proj z) (h t))
      rcases hξconj_A x j.val with hconj | hconj
      · exact Or.inl (fun t ↦ by simpa only [hf, ξA, hξagree] using hconj (-t))
      · exact Or.inr (fun t ↦ by simpa only [hf, ξA, hξagree] using hconj (-t))
  let pB := factorProductSubgroupMap S₀ B₀ p (fun i ↦ Bᵣ[i]) hB
  have hlogProd (i : Option ι) (x : Bᵣ[i]) :
      (ℓ₀ (pB (Pi.mulSingle i x))).toAdd = d i (ℓ i x).toAdd := by
    have huP := factorProductSubgroupMap_mulSingle_coe S₀ B₀ p (fun i ↦ Bᵣ[i]) hB u hcomm hprod i x
    have hpx : (C.proj.comp (G₀).subtype).subgroupComap B (pB (Pi.mulSingle i x)) =
        (qR i).subgroupComap B x := by
      apply Subtype.ext
      change C.proj ((pB (Pi.mulSingle i x) : G₀) : X) = qR i (x : R[i])
      exact (congrArg (fun z : G₀ ↦ C.proj (z : X)) huP).trans
        ((congrArg C.proj (DFunLike.congr_fun (hu i) (x : R[i]))).trans (hqR i x).symm)
    change (ℓA ((C.proj.comp (G₀).subtype).subgroupComap B (pB (Pi.mulSingle i x)))).toAdd =
      d i (ℓH i ((s[i]).subgroupComap (B.comap (f i)) x)).toAdd
    rw [hpx]
    exact (hlogH i ((s[i]).subgroupComap (B.comap (f i)) x)).symm
  have hFactor (i : ι) := by
    let : ConnectedSpace (H (some i)) := product.base_connected i
    let : Finite (f (some i)).ker := product.base_finite_kernel i
    have hConnR : ConnectedSpace (m (some i)).ker := by
      let : SimplyConnectedSpace (m (some i)).ker := hsimplyR (some i)
      infer_instance
    let : IsIrreducible (σ i) := hσ i
    exact originalLeviFactor_exists_compactType_and_unitarizable_iff
      (F := E' (some i)) (FQ := E' (some i)) (EB := Eᵦ' (some i))
      (EK := Eₖ' (some i)) (FQₖ := Eₖ' (some i))
      C (f (some i)) B K κ hκ ξA hsξA hξA₀ hξAneg hκlevel hκend (hlift i)
      ℓA (d (some i)).toLinearMap (hd i) (r (some i)) (ν.comp (d (some i)).toLinearMap)
      hirrρ hzρ (product.full_projection_covering i).isLocalHomeomorph
      (product.full_connected_or_split i) (hsq i)
      (bF i) (kF i) (hBKF i) (hbF i) (hkF i) (mF i) (m (some i))
      (connF := hConnF i) (connR := hConnR)
      (hmF i) (hm (some i)) (hretF i) (hretR (some i)) (ℓF i) (ℓ (some i)) (hℓF i) (fun _ ↦ rfl)
      (fun x ↦ hlogH (some i) ((D[some i]).proj.subgroupComap (B.comap (f (some i))) x))
      (fun x ↦ hlogH (some i) ((s[some i]).subgroupComap (B.comap (f (some i))) x))
      (γ (some i)) (hsγ (some i)) (hγ₀ (some i)) (hγmul (some i)) (hγper (some i)) (hγgen (some i))
      (endR (some i)) (hend (some i)) (hgenEnd i) (hmatchA (some i)) (hrot i) (σ i) (hσemb i)
  choose η hη hcompactData hsplitCompare hcompare using hFactor
  let hI := (exists_factorProductCartanMap S₀ B₀ K₀ p (fun i ↦ Bᵣ[i]) (fun i ↦ Kᵣ[i])
    (fun i ↦ Mᵣ[i]) (fun _ ↦ rfl) hB hK).choose
  let qM := factorProductSubgroupMap S₀ (B₀ ⊓ K₀) p (fun i ↦ Mᵣ[i]) hI
  let qi (i : Option ι) := qM.comp (MonoidHom.mulSingle (fun j ↦ ↥(Mᵣ[j])) i)
  have hρcoord (i : Option ι) : ρ₀.comp (qi i) = ρ.comp (jRA i) := by
    apply MonoidHom.ext
    intro x
    have hx : eM (qi i x) = jRA i x := by
      apply Subtype.ext
      exact DFunLike.congr_fun
        (originalLevi_cartanCoordinate_eq_second_projection C B K L hM S₀ p
          (fun i ↦ Bᵣ[i]) (fun i ↦ Kᵣ[i]) u wR hu hcomm hprod hB hK i) x
    exact congrArg ρ hx
  refine ⟨mF, η, hmF, hConnF, hretF, hprojF, hη, ?_, ?_, ?_⟩
  · intro i hconn
    have h : OriginalLeviFullCompactData (EK := Eₖ' (some i)) (D[some i])
        (Bbase[some i]) (Kbase[some i])
        (fun a t ↦ s[some i] (γ (some i) a t)) (σ i) (η i) := hcompactData i hconn
    have hrotEq : (fun a t ↦ s[some i] (γ (some i) a t)) =
        (fun a t ↦ p_H i a (sl2Rotation t)) :=
      funext fun a ↦ funext (hγproj i a)
    rw [hrotEq] at h
    exact h
  · intro i hs
    exact hsplitCompare i hs (m_H (some i)) (hm_H (some i)) (hret_H (some i)) (ℓH (some i))
      (fun _ ↦ rfl)
  refine leviProduct_unitarizable_iff_splitCenter_and_full_factors
    B₀ K₀ S₀ hK₀ hBS b₀ k₀ hBK₀ hb₀ hk₀ p hp hcover (fun i ↦ Bᵣ[i]) (fun i ↦ Kᵣ[i]) hB hK
    bR kR hBKR hbR hkR m₀ hm₀ hret₀ m hm ℓ₀ ℓ hℓ₀ hℓ r₀ r ν d κ₀ hκ₀
    γ ξ hsγ hsξ hγ₀ hξ₀ hγmul hγper hγgen hξneg hκ₀level hκend endR hBZ hKZ hrZ Z hdZ
    (fun i ↦ BF[some i]) (fun i ↦ KF[some i]) mF ℓF σ η
    hlogProd (fun i ↦ (hnorm i).1) htrace (fun i ↦ (hnorm i).2)
    hretR hℓR hend hmatch hℓM hirrρ₀ ?_
  intro i τ hτ he _ _ _ μ hμ hres hlevel
  let : IsIrreducible τ.ρ := hτ
  have hEmb := congrArg (fun σ₀ : Representation ℂ (Mᵣ[some i]) U ↦
    ∃ e : IntertwiningMap τ.ρ σ₀, Function.Injective e) (hρcoord (some i))
  exact hcompare i τ.ρ μ hμ hres hlevel (hEmb.mp he)

end

end Langlands.RealCoveringGroups
