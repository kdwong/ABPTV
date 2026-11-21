import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviEquation84
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviFactorInducingData

/-! # The ambient comparison from the two original algebraic Levis -/

noncomputable section

open LieAlgebra LieModule RealCoveringGroup Representation
open scoped Classical ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local instance : ENat.LEInfty (minSmoothness ℝ 3) :=
  ⟨by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩

local notation "Chart" F:arg => 𝓘(ℝ, F)
local notation "Tangent" F:arg H:arg => GroupLieAlgebra (Chart F) H

local instance leviComparisonTangentFiniteDimensional {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group G] [TopologicalSpace G] [ChartedSpace F G] :
    FiniteDimensional ℝ (Tangent F G) :=
  inferInstanceAs (FiniteDimensional ℝ F)

variable {ι G X : Type} [Fintype ι] [DecidableEq ι]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [T2Space X]
  (C : AlgebraicDoubleCover G X) (B L : Subgroup G) (θ : MulAut G)
  {H : ι → Type} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]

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

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5300000 in
/-- Apply the two algebraic Levi conclusions at the same dominant imaginary
parameter. The normalized induction equivalences are evaluated at the
Levi retractions supplied by these conclusions. The Cartan restrictions
used in the factor comparisons are characterized by their simple coroots.

Blueprint: unitary_shimura.complex_parameter_reduction
-/
theorem originalLevis_ambientUnitary_iff_of_algebraicLevi_conclusions
    {V V' U ι' : Type} {F A EK ET EC Aref Y : ι → Type} {A' : ι' → Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup V'] [NormedSpace ℝ V']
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
    [∀ i, AddCommGroup (A' i)] [∀ i, Module ℝ (A' i)] [∀ i, TopologicalSpace (A' i)]
    [∀ i, AddCommGroup (Aref i)] [∀ i, Module ℝ (Aref i)]
    [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)]
    [∀ i, ChartedSpace (F i) (H i)] [∀ i, LieGroup (Chart (F i)) ∞ (H i)]
    (hC : IsTopologicalDoubleCover C)
    (B_H K_H : ∀ i, Subgroup (H i))
    (m : ∀ i, B_H i →* ↥(B_H i ⊓ K_H i))
    [∀ i, SimplyConnectedSpace (m i).ker] [∀ i, LocallyPathConnectedSpace (m i).ker]
    (hm : ∀ i, Continuous (m i)) (hret : ∀ i z, m i (Subgroup.inclusion inf_le_left z) = z)
    (ℓ : B →* Multiplicative V) (ℓH : ∀ i, B_H i →* Multiplicative (A i))
    (r₀ : Finset (V →ₗ[ℝ] ℝ)) (r : ∀ i, Finset (A i →ₗ[ℝ] ℝ))
    (νV : V →ₗ[ℝ] ℂ) (Z : Submodule ℝ V)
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
    {G' : Type} [Group G'] [TopologicalSpace G']
    (B' K' L' : Subgroup G') (ℓ' : B' →* Multiplicative V')
    (κ' : Representation ℂ K' ℂ) (r₀' : Finset (V' →ₗ[ℝ] ℝ))
    {I : ι → Type} {I' : ι' → Type}
    (b : ∀ i, Module.Basis (I i) ℝ (A i)) (b' : ∀ j, Module.Basis (I' j) ℝ (A' j))
    (γ : ∀ i, I i → V) (γ' : ∀ j, I' j → V')
    (covered : ι → Prop) (matchComponent : ι ≃ ι')
    (D₀ : V' ≃ₗ[ℝ] V) (Z' : Submodule ℝ V') (hZ : Z'.map D₀.toLinearMap = Z)
    (S' : ∀ j, Set (A' j →ₗ[ℝ] ℂ))
    (D_ref : ∀ i, Aref i →ₗ[ℝ] A i) (S_ref : ∀ i, Set (Aref i →ₗ[ℝ] ℂ))
    (U_G U_G' : Prop) :
    let BL' := B'.comap L'.subtype
    let KL' := K'.comap L'.subtype
    let κ_L' := κ'.comp (L'.subtype.subgroupComap K')
    let δ_L' := κ_L'.comp (Subgroup.inclusion (show BL' ⊓ KL' ≤ KL' from inf_le_right))
    let ℓ_L' := ℓ'.comp (L'.subtype.subgroupComap B')
    let ν' := νV.comp D₀.toLinearMap
    let p_L := C.proj.subgroupComap L
    let hcov := preimage_proj_isCoveringMap C L hC
    (∃ (n : ℕ) (cL : ChartedSpace (Fin n → ℝ) L), letI := cL
      ∃ lL : LieGroup (Chart (Fin n → ℝ)) ∞ L, letI := lL
      ∃ (m_L : BL →* ↥(BL ⊓ KL)) (u : ∀ i, H i →* L)
        (hu : ∀ i, Continuous (L.subtype.comp (u i))),
        let f i := L.subtype.comp (u i)
        ∃ (eB : B_H = fun i ↦ B.comap (f i)) (eK : K_H = fun i ↦ (K).comap (f i))
          (d : ∀ i, A i →L[ℝ] V),
          let m₀ : ∀ i, B.comap (f i) →* ↥(B.comap (f i) ⊓ (K).comap (f i)) :=
            cast (congrArg₂ (fun P Q : ∀ i, Subgroup (H i) ↦
              ∀ i, P i →* ↥(P i ⊓ Q i)) eB eK) m
          let ℓ₀ : ∀ i, B.comap (f i) →* Multiplicative (A i) :=
            cast (congrArg (fun P : ∀ i, Subgroup (H i) ↦
              ∀ i, P i →* Multiplicative (A i)) eB) ℓH
          (∀ i x, d i (b i x) = γ i x) ∧
          (∀ i, OriginalLeviFactorCoverCases C (C_H i) (f i) (covered i)) ∧
          OriginalLeviEquation82b C B L θ u (E_L := Fin n → ℝ) (F := F) (EK := EK)
            hC hu m_L m₀ ℓ ℓ₀ r₀ r νV Z d κ (fun i α t ↦ (C_H i).proj (rot_H i α t))) →
    (∃ (n' : ℕ) (cL' : ChartedSpace (Fin n' → ℝ) L'), letI := cL'
      ∃ lL' : LieGroup (Chart (Fin n' → ℝ)) ∞ L', letI := lL'
      ∃ (m_L' : BL' →* ↥(BL' ⊓ KL')) (d' : ∀ j, A' j →L[ℝ] V'),
        Continuous m_L' ∧ (∀ z, m_L' (Subgroup.inclusion inf_le_left z) = z) ∧
        (∀ j y, d' j (b' j y) = γ' j y) ∧
        (normalizedPrincipalSeriesUnitarizable (F := Fin n' → ℝ)
          BL' KL' m_L' ℓ_L' δ_L' r₀' ν' κ_L' ↔
          (∀ x : Z', (ν' x).re = 0) ∧ ∀ j, (ν'.comp (d' j).toLinearMap) ∈ S' j)) →
    (∀ (n : ℕ) [ChartedSpace (Fin n → ℝ) L] [LieGroup (Chart (Fin n → ℝ)) ∞ L]
      (m_L : BL →* ↥(BL ⊓ KL)),
      letI : ChartedSpace (Fin n → ℝ) L̃ := localHomeomorphPullbackChartedSpace hcov.isLocalHomeomorph
      letI : LieGroup (Chart (Fin n → ℝ)) ∞ L̃ :=
        localHomeomorphPullback_lieGroup p_L hcov.isLocalHomeomorph
      let κ_L := κ.comp (L̃.subtype.subgroupComap (C.preimage K))
      let δ_L := κ_L.comp (Subgroup.inclusion (show B̃L ⊓ K̃L ≤ K̃L from inf_le_right))
      let ℓ_L := ℓ.comp ((C.proj.comp L̃.subtype).subgroupComap B)
      ∀ (m₀ : B̃L →* ↥(B̃L ⊓ K̃L)), Continuous m₀ →
        (∀ z, m₀ (Subgroup.inclusion inf_le_left z) = z) →
        (p_L.subgroupComap (BL ⊓ KL)).comp m₀ = m_L.comp (p_L.subgroupComap BL) →
        (U_G ↔ normalizedPrincipalSeriesUnitarizable (F := Fin n → ℝ)
          B̃L K̃L m₀ ℓ_L δ_L r₀ νV κ_L)) →
    (∀ (n' : ℕ) [ChartedSpace (Fin n' → ℝ) L'] [LieGroup (Chart (Fin n' → ℝ)) ∞ L']
      (m_L' : BL' →* ↥(BL' ⊓ KL')), Continuous m_L' →
      (∀ z, m_L' (Subgroup.inclusion inf_le_left z) = z) →
      (U_G' ↔ normalizedPrincipalSeriesUnitarizable (F := Fin n' → ℝ)
        BL' KL' m_L' ℓ_L' δ_L' r₀' ν' κ_L')) →
    (∀ (d : ∀ i, A i →L[ℝ] V) (d' : ∀ j, A' j →L[ℝ] V'),
      (∀ i x, d i (b i x) = γ i x) → (∀ j y, d' j (b' j y) = γ' j y) →
      (∀ i, ¬ covered i →
        ∃ f : A' (matchComponent i) →ₗ[ℝ] A i,
          D₀.toLinearMap.comp (d' (matchComponent i)).toLinearMap = (d i).toLinearMap.comp f ∧
          ∀ η, SphericalPrincipalSeriesUnitarizable (F := F i) (B_H i) (K_H i) (m i) (ℓH i)
            (r i) η ↔ η.comp f ∈ S' (matchComponent i)) ∧
      (∀ i, covered i →
        ∃ f : A' (matchComponent i) →ₗ[ℝ] Aref i,
          D₀.toLinearMap.comp (d' (matchComponent i)).toLinearMap =
            (d i).toLinearMap.comp ((D_ref i).comp f) ∧
          ∀ η, η ∈ S_ref i ↔ η.comp f ∈ S' (matchComponent i))) →
    (∀ i, covered i →
      let p := (C_H i).proj
      let h := (hC_H i).isLocalHomeomorph
      letI : ChartedSpace (F i) (Y i) := localHomeomorphPullbackChartedSpace h
      letI : LieGroup (Chart (F i)) ∞ (Y i) := localHomeomorphPullback_lieGroup p h
      ∀ mE : (C_H i).preimage (B_H i) →* (C_H i).preimage (B_H i ⊓ K_H i),
        Continuous mE →
        (∀ z, mE (Subgroup.inclusion (Subgroup.comap_mono inf_le_left) z) = z) →
        (p.subgroupComap (B_H i ⊓ K_H i)).comp mE = (m i).comp (p.subgroupComap (B_H i)) →
        RealGenuineSphericalComparison (FE := F i) (C_H i) (B_H i) (K_H i)
          (prescribedRootElements (hR_H i)) (compactRootVectors (hR_H i))
          mE (ℓH i) (r i) (D_ref i) (S_ref i)) →
    (U_G ↔ U_G') := by
  classical
  intro BL' KL' κ_L' δ_L' ℓ_L' ν' p_L hcov hcovering hlinear h82a h83a hfactor hreal
  obtain ⟨n, cL, lL, m_L, u, hu, eB, eK, d, hd, hcases, h82b⟩ := hcovering
  obtain ⟨n', cL', lL', m_L', d', hm_L', hret_L', hd', h83b⟩ := hlinear
  let := cL
  let := lL
  let := cL'
  let := lL'
  obtain ⟨hsplit, hcovered⟩ := hfactor d d' hd hd'
  have hs (i : ι) : ∃ f : A' (matchComponent i) →ₗ[ℝ] A i,
      ¬ covered i →
        D₀.toLinearMap.comp (d' (matchComponent i)).toLinearMap = (d i).toLinearMap.comp f ∧
        ∀ η, SphericalPrincipalSeriesUnitarizable (F := F i) (B_H i) (K_H i) (m i) (ℓH i)
          (r i) η ↔ η.comp f ∈ S' (matchComponent i) := by
    by_cases hi : covered i
    · exact ⟨0, fun h ↦ (h hi).elim⟩
    · obtain ⟨f, hf⟩ := hsplit i hi
      exact ⟨f, fun _ ↦ hf⟩
  have hn (i : ι) : ∃ f : A' (matchComponent i) →ₗ[ℝ] Aref i,
      covered i →
        D₀.toLinearMap.comp (d' (matchComponent i)).toLinearMap =
          (d i).toLinearMap.comp ((D_ref i).comp f) ∧
        ∀ η, η ∈ S_ref i ↔ η.comp f ∈ S' (matchComponent i) := by
    by_cases hi : covered i
    · obtain ⟨f, hf⟩ := hcovered i hi
      exact ⟨f, fun _ ↦ hf⟩
    · exact ⟨0, fun h ↦ (hi h).elim⟩
  choose F_split hF_split using hs
  choose F_cov hF_cov using hn
  have hE (i : ι) := exists_leviFactor_inducing_retraction_of_covering
    (C_H i).proj (hC_H i) (B_H i) (K_H i) (m i) (hm i) (hret i)
  choose mE hmE hretE hprojE _ _ using hE
  have hretE' (i : ι) :
      (mE i).comp (Subgroup.inclusion (Subgroup.comap_mono inf_le_left)) =
        MonoidHom.id ((C_H i).preimage (B_H i ⊓ K_H i)) :=
    MonoidHom.ext (hretE i)
  let U_L' := normalizedPrincipalSeriesUnitarizable (F := Fin n' → ℝ)
    BL' KL' m_L' ℓ_L' δ_L' r₀' ν' κ_L'
  have hmatched := originalLevis_ambientUnitary_iff_of_matched_factors
    (E_L := Fin n → ℝ) (F := F) (EK := EK) (ET := ET) (EC := EC)
    C B L θ u hC hu B_H K_H eB eK m_L m ℓ ℓH r₀ r νV Z d κ
    C_H hC_H θ_H hK hθ_H hθi_H a_H φ_H rot_H hR_H mE hmE hretE' h82b
    covered hcases D₀ Z' hZ matchComponent (fun j ↦ (d' j).toLinearMap) S'
    D_ref S_ref F_split F_cov (fun i hi ↦ (hF_split i hi).1) (fun i hi ↦ (hF_cov i hi).1)
    (fun i hi ↦ (hF_split i hi).2) (fun i hi ↦ (hF_cov i hi).2)
    U_G U_G' U_L'
  exact hmatched (h82a n m_L) (h83a n' m_L' hm_L' hret_L') h83b
    (fun i hi ↦ hreal i hi (mE i) (hmE i) (hretE i) (hprojE i))

end Langlands.RealCoveringGroups
