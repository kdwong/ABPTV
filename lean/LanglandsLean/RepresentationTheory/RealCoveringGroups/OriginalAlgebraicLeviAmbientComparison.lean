import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviEquation84

/-! # The ambient comparison from the two original algebraic Levis -/

noncomputable section

open LieAlgebra LieModule RealCoveringGroup Representation
open scoped Classical ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing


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
set_option maxHeartbeats 15000000 in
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
  subst B_H
  subst K_H
  let f (i : ι) := L.subtype.comp (u i)
  let Bᵢ (i : ι) := B.comap (f i)
  let Kᵢ (i : ι) := (K).comap (f i)
  let Q (i : ι) := doubleCoverPullbackSubgroup C (f i)
  let D (i : ι) := doubleCoverPullback C (f i)
  let : ChartedSpace (Fin n → ℝ) L̃ := localHomeomorphPullbackChartedSpace hcov.isLocalHomeomorph
  let : LieGroup (Chart (Fin n → ℝ)) ∞ L̃ :=
    localHomeomorphPullback_lieGroup p_L hcov.isLocalHomeomorph
  obtain ⟨hsplit, hcovered⟩ := hfactor d d' hd hd'
  obtain ⟨hrealFactor, m₀, hm₀, hret₀, hproj₀, ⟨T, hirr⟩, h82⟩ := h82b
  obtain ⟨mF, η, hmF, hconnF, hretF, _, hη, hdata, hsplitFactor, h82⟩ := h82 T hirr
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
  let η₁ (j : ι') := ν'.comp (d' j).toLinearMap
  let factor (i : ι) : Prop :=
    let hP := (isTopologicalDoubleCover_doubleCoverPullback C (f i) hC (hu i)).isLocalHomeomorph
    letI : ChartedSpace (F i) (Q i) := localHomeomorphPullbackChartedSpace hP
    letI : LieGroup (Chart (F i)) ∞ (Q i) := localHomeomorphPullback_lieGroup (D i).proj hP
    normalizedPrincipalSeriesUnitarizable (F := F i)
      ((D i).preimage (Bᵢ i)) ((D i).preimage (Kᵢ i)) (mF i)
      ((ℓH i).comp ((D i).proj.subgroupComap (Bᵢ i))) (T i).toRepresentation (r i) (η₀ i) (η i)
  have hfactor (i : ι) : factor i ↔ η₁ (matchComponent i) ∈ S' (matchComponent i) := by
    by_cases hc : covered i
    · obtain ⟨F₀, hSquare, hS⟩ := hcovered i hc
      obtain ⟨e, he, hz⟩ := (hcases i).2 hc
      let : ConnectedSpace (Q i) := e.symm.surjective.connectedSpace e.symm.continuous
      let : IsIrreducible (T i).toRepresentation := hirr i
      let hP := (isTopologicalDoubleCover_doubleCoverPullback C (f i) hC (hu i)).isLocalHomeomorph
      let hE := (hC_H i).isLocalHomeomorph
      let : ChartedSpace (F i) (Q i) := localHomeomorphPullbackChartedSpace hP
      let : LieGroup (Chart (F i)) ∞ (Q i) := localHomeomorphPullback_lieGroup (D i).proj hP
      let : ChartedSpace (F i) (Y i) := localHomeomorphPullbackChartedSpace hE
      let : LieGroup (Chart (F i)) ∞ (Y i) := localHomeomorphPullback_lieGroup (C_H i).proj hE
      obtain ⟨mE, hmE, hretE, hprojE, _, _, _⟩ :=
        exists_leviFactor_inducing_retraction_and_section_of_covering
          (C_H i).proj (hC_H i) (Bᵢ i) (Kᵢ i) (m i) (hm i) (hret i)
      have hunit : factor i ↔ (η₀ i).comp (D_ref i) ∈ S_ref i := by
        let factorCover := D i
        let referenceCover := C_H i
        let τ := (T i).toRepresentation
        let μ := η i
        let rot := rot_H i
        let N := (Bᵢ i) ⊓ (Kᵢ i)
        let mQ : (Bᵢ i).comap factorCover.proj →* N.comap factorCover.proj := mF i
        let : ConnectedSpace mQ.ker := hconnF i
        let eK := coveringPreimageContinuousMulEquiv factorCover.proj referenceCover.proj e he (Kᵢ i)
        let eM := coveringPreimageContinuousMulEquiv factorCover.proj referenceCover.proj e he N
        let τE := τ.comp eM.symm.toMonoidHom
        let μE := μ.comp eK.symm.toMonoidHom
        obtain ⟨hτz, cK, lK, γ, hγ₀, hμ, hγc, hproj, hEnd, hlevel⟩ := hdata i inferInstance
        let : ChartedSpace (EK i) ((Kᵢ i).comap factorCover.proj) := cK
        let : LieGroup 𝓘(ℝ, EK i) ∞ ((Kᵢ i).comap factorCover.proj) := lK
        have hrot (α : (a_H i).root) : (fun t ↦ eK (γ α t)) = rot α := by
          have hc : Continuous (fun t ↦ e (γ α t : (Q i))) :=
            e.continuous.comp (continuous_subtype_val.comp (hγc α))
          have hc' : Continuous (fun t ↦ (rot α t : (Y i))) :=
            continuous_subtype_val.comp ((hR_H i).2.2.2.2.2 α).2.1.1.continuous
          have hcomp : (referenceCover.proj : (Y i) → (H i)) ∘ (fun t ↦ e (γ α t : (Q i))) =
              (referenceCover.proj : (Y i) → (H i)) ∘ (fun t ↦ (rot α t : (Y i))) := by
            funext t
            exact (he (γ α t : (Q i))).trans (hproj α t)
          have hzero : e (γ α 0 : (Q i)) = (rot α 0 : (Y i)) := by
            rw [hγ₀ α, (show rot α 0 = 1 from ((hR_H i).2.2.2.2.2 α).2.1.2.1)]
            exact e.map_one
          have heq := (hC_H i).eq_of_comp_eq hc hc' hcomp 0 hzero
          exact funext (fun t ↦ Subtype.ext (congrFun heq t))
        have hspec (α : (a_H i).root) : ¬ Module.End.HasEigenvalue (τE (prescribedRootElements (hR_H i) α)) (-1) := by
          obtain ⟨x, hx, hno⟩ := hEnd α
          have hequiv : eM x = prescribedRootElements (hR_H i) α := by
            apply Subtype.ext
            exact (congrArg (fun y : factorCover.preimage (Kᵢ i) ↦ e (y : (Q i))) hx).trans
              (congrArg Subtype.val (congrFun (hrot α) Real.pi))
          change ¬ Module.End.HasEigenvalue (τ (eM.symm (prescribedRootElements (hR_H i) α))) (-1)
          rw [← hequiv, eM.symm_apply_apply]
          exact hno
        have hsign : τE (preimageCover referenceCover N).z = -1 := by
          have heq : eM (preimageCover factorCover N).z = (preimageCover referenceCover N).z := Subtype.ext hz
          change τ (eM.symm (preimageCover referenceCover N).z) = -1
          rw [← heq, eM.symm_apply_apply]
          exact hτz
        have hγeq (α : (a_H i).root) : (fun t ↦ eK.symm (rot α t)) = γ α :=
          funext fun t ↦ by rw [← congrFun (hrot α) t, eK.symm_apply_apply]
        have hirr : Representation.IsIrreducible τE :=
          (irreducible_comp_surjective_iff eM.symm.toMonoidHom eM.symm.surjective τ).mpr inferInstance
        have hτG : (preimageCover referenceCover N).IsGenuine τE := fun v ↦
          congrArg (fun T : Module.End ℂ (T i).toSubmodule ↦ T v) hsign
        let iE : referenceCover.preimage N →* referenceCover.preimage (Kᵢ i) := Subgroup.inclusion (Subgroup.comap_mono inf_le_right)
        let iQ : N.comap factorCover.proj →* (Kᵢ i).comap factorCover.proj := Subgroup.inclusion (Subgroup.comap_mono inf_le_right)
        have hresE : μE.comp iE = τE := by
          apply MonoidHom.ext
          intro x
          change μ (eK.symm (iE x)) = τ (eM.symm x)
          have h : eK.symm (iE x) = iQ (eM.symm x) := Subtype.ext rfl
          rw [h]
          exact DFunLike.congr_fun (hη i) (eM.symm x)
        have hμG : (preimageCover referenceCover (Kᵢ i)).IsGenuine μE := by
          intro v
          exact (DFunLike.congr_fun (DFunLike.congr_fun hresE (preimageCover referenceCover N).z) v).trans (hτG v)
        let : Representation.IsIrreducible (μE.comp iE) := hresE.symm ▸ hirr
        have hμirr : Representation.IsIrreducible μE := isIrreducible_of_restriction μE iE
        let : ChartedSpace (EC i) ((Kᵢ i).comap referenceCover.proj) :=
          (inferInstance : ChartedSpace (EC i) ((C_H i).preimage ((K).comap (L.subtype.comp (u i)))))
        let : LieGroup (Chart (EC i)) ∞ ((Kᵢ i).comap referenceCover.proj) :=
          (inferInstance : LieGroup (Chart (EC i)) ∞ ((C_H i).preimage ((K).comap (L.subtype.comp (u i)))))
        have heKs : ContMDiff 𝓘(ℝ, EC i) 𝓘(ℝ, EK i) ∞ (eK.symm : ((Kᵢ i).comap referenceCover.proj) → (Kᵢ i).comap factorCover.proj) :=
          TauCeti.Lie.contMDiff_of_continuous_monoidHom eK.symm.toMonoidHom eK.symm.continuous
        let hμE := hμ.comp eK.symm.toMonoidHom heKs
        have hr (α : (a_H i).root) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EC i) ∞ (rot α) :=
          ((hR_H i).2.2.2.2.2 α).2.1.1
        have hγsmooth (α : (a_H i).root) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EK i) ∞ (γ α) := by
          rw [← hγeq α]
          exact heKs.comp (hr α)
        have hlevelE := hasRepresentationLevelAtMost_comp_of_restricted_rotations inferInstance
          μ hμ eK.symm.toMonoidHom heKs id γ rot hγsmooth hr hγ₀
          (fun α ↦ ((hR_H i).2.2.2.2.2 α).2.1.2.1) (fun α t ↦ congrFun (hγeq α) t)
          (1 / 2) hlevel
        have hback : μE.comp
            (coveringPreimageContinuousMulEquiv factorCover.proj referenceCover.proj e he (Kᵢ i)).toMonoidHom = μ :=
          MonoidHom.ext fun x ↦ congrArg μ (eK.symm_apply_apply x)
        let : DiscreteTopology (N.comap referenceCover.proj) := (inferInstance : DiscreteTopology
          ((C_H i).preimage (B.comap (L.subtype.comp (u i)) ⊓ (K).comap (L.subtype.comp (u i)))))
        have hcomparison :=
          normalizedPrincipalSeries_distinguished_unitarizable_iff_of_coveringEquiv
            (FQ := F i) (FE := F i) (B := Bᵢ i) («K» := Kᵢ i) (M := N)
            factorCover.proj referenceCover.proj e he inf_le_left mQ mE hmE (hretF i)
            (MonoidHom.ext hretE) (ℓH i) τ (r i) (η₀ i) μE
        have hreference :=
          hreal i hc mE hmE hretE hprojE τE μE hμE hirr hspec hμG hμirr hresE hlevelE (η₀ i) (hrealFactor i)
        simpa only [factor, hback] using! hcomparison.trans hreference
      have hparam : ((η₀ i).comp (D_ref i)).comp F₀ = η₁ (matchComponent i) := by
        ext x
        exact congrArg νV (DFunLike.congr_fun hSquare x).symm
      simpa only [hparam, factor] using! hunit.trans (hS ((η₀ i).comp (D_ref i)))
    · obtain ⟨F₀, hSquare, hS⟩ := hsplit i hc
      have hunit := hsplitFactor i ((hcases i).1 hc)
      have hparam : (η₀ i).comp F₀ = η₁ (matchComponent i) := by
        ext x
        exact congrArg νV (DFunLike.congr_fun hSquare x).symm
      simpa only [hparam, factor] using! hunit.trans (hS (η₀ i))
  have h84 :
      ((∀ x : Z, (νV (x : V)).re = 0) ∧ ∀ i, factor i) ↔
      ((∀ x : Z', (νV (D₀ x)).re = 0) ∧ ∀ j, η₁ j ∈ S' j) :=
    and_congr hcenter ((forall_congr' hfactor).trans
      (matchComponent.surjective.forall (p := fun j ↦ η₁ j ∈ S' j)).symm)
  have hCoverLevi := h82a n m_L m₀ hm₀ hret₀ hproj₀
  exact hCoverLevi.trans (h82.trans (h84.trans (h83b.symm.trans (h83a n' m_L' hm_L' hret_L').symm)))

end Langlands.RealCoveringGroups
