import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLinearLeviProductUnitarity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviSplitCentralFactor
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviSplitCenterProductSubgroups

/-! # The full linear factors of the original Levi constituent -/

noncomputable section

open LieGroups Representation
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] realVectorGroupChartedSpace realVectorGroupLieGroup
  openSubgroupChartedSpace openSubgroupLieGroup

local notation "Chart" E:arg => 𝓘(ℝ, E)
local notation "Tangent" E:arg G:arg => GroupLieAlgebra (Chart E) G

local instance : ENat.LEInfty (minSmoothness ℝ 3) :=
  ⟨by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩

private def adjointTrace
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group H] [TopologicalSpace H] [ChartedSpace E H] [LieGroup (Chart E) ∞ H]
    (X : Tangent E H) : ℝ :=
  LinearMap.trace ℝ (Tangent E H) (LieAlgebra.ad ℝ (Tangent E H) X)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 300000 in
/-- For the prescribed split centre and original linear factors, the
distinguished Levi constituent is unitarizable exactly when the central
parameter is purely imaginary and every full factor constituent at its
restricted parameter is unitarizable. The covering is the given product
onto the Levi identity component. The inducing maps on its simple
coordinates are obtained by restriction from the given full factors.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem isUnitarizableDistinguishedConstituent_iff_linearLevi_splitCenter_and_full_factors.{u}
    {ι G E EB EK : Type*} {V : Type u} [Fintype ι] [DecidableEq ι]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (B K L : Subgroup G) [ChartedSpace E L] [LieGroup (Chart E) ∞ L]
    [Finite ↥(B ⊓ K)] (hsq : ∀ x : ↥(B ⊓ K), x ^ 2 = 1)
    (κ : Representation ℂ K ℂ)
    (hκ : ∀ x : (Subgroup.connectedComponentOfOne G).comap K.subtype, κ (x : K) = 1)
    (Z : Submodule ℝ V)
    (htr_Z : ∀ X : Tangent Z (Multiplicative Z),
      LinearMap.trace ℝ _ (LieAlgebra.ad ℝ _ X) = 0)
    {H F J A : ι → Type u} {W : ι → Type}
    [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)] [∀ i, IsTopologicalGroup (H i)]
    [∀ i, T2Space (H i)]
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    [∀ i, CompleteSpace (F i)] [∀ i, FiniteDimensional ℝ (F i)]
    [∀ i, NormedAddCommGroup (J i)] [∀ i, NormedSpace ℝ (J i)] [∀ i, FiniteDimensional ℝ (J i)]
    [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)] [∀ i, FiniteDimensional ℝ (W i)]
    [∀ i, NormedAddCommGroup (A i)] [∀ i, NormedSpace ℝ (A i)] [∀ i, FiniteDimensional ℝ (A i)]
    [∀ i, ChartedSpace (F i) (H i)] [∀ i, LieGroup (Chart (F i)) ∞ (H i)]
    (B_H K_H : ∀ i, Subgroup (H i))
    [∀ i, ChartedSpace (J i) (B_H i)] [∀ i, LieGroup (Chart (J i)) ∞ (B_H i)]
    [∀ i, ChartedSpace (W i) (K_H i)] [∀ i, LieGroup (Chart (W i)) ∞ (K_H i)]
    [∀ i, CompactSpace (K_H i)] [∀ i, Finite ↥(B_H i ⊓ K_H i)]
    (hsq_H : ∀ i (x : ↥(B_H i ⊓ K_H i)), x ^ 2 = 1)
    (hmeet : ∀ i (x : H i), ∃ z : ↥(B_H i ⊓ K_H i), (z : H i) ∈ connectedComponent x)
    (μ : ∀ i, Representation ℂ (K_H i) ℂ)
    (hμ : ∀ i (x : (Subgroup.connectedComponentOfOne (H i)).comap (K_H i).subtype),
      μ i (x : K_H i) = 1)
    (m : ∀ i, B_H i →* ↥(B_H i ⊓ K_H i))
    [∀ i, SimplyConnectedSpace (m i).ker] [∀ i, LocallyPathConnectedSpace (m i).ker]
    (hm : ∀ i, Continuous (m i))
    (hret : ∀ i (z : ↥(B_H i ⊓ K_H i)), m i (Subgroup.inclusion inf_le_left z) = z)
    (ℓ : ∀ i, B_H i →* Multiplicative (A i))
    (hℓ : ∀ i, ContMDiff (Chart (J i)) (Chart (A i)) ∞ (fun x ↦ (ℓ i x).toAdd))
    (hℓM : ∀ i (z : ↥(B_H i ⊓ K_H i)), ℓ i (Subgroup.inclusion inf_le_left z) = 1)
    (bH : ∀ i, H i → B_H i) (kH : ∀ i, H i → K_H i)
    (hbH : ∀ i, ContMDiff (Chart (F i)) (Chart (J i)) ∞ (bH i))
    (hkH : ∀ i, ContMDiff (Chart (F i)) (Chart (W i)) ∞ (kH i))
    (hBK_H : ∀ i (x : H i), (bH i x : H i) * (kH i x : H i) = x ∧ m i (bH i x) = 1)
    (roots : ∀ i, Finset (A i →ₗ[ℝ] ℝ))
    (c : ∀ i, A i →L[ℝ] V) :
    let M i := mfderiv (Chart (J i)) (Chart (A i)) (fun x ↦ (ℓ i x).toAdd) 1
    (∀ i, Function.Surjective (M i)) →
    (∀ i (X : Tangent (J i) (B_H i)), (∑ α ∈ roots i, α) (M i X) =
      LinearMap.trace ℝ (Tangent (J i) (B_H i)) (LieAlgebra.ad ℝ (Tangent (J i) (B_H i)) X)) →
    let S := Subgroup.connectedComponentOfOne L
    let T i := Subgroup.connectedComponentOfOne (H i)
    let D i := (B_H i).comap (T i).subtype
    let Q i := (K_H i).comap (T i).subtype
    let q_D i := (T i).subtype.subgroupComap (B_H i)
    let B₀ := B.comap L.subtype
    let K₀ := K.comap L.subtype
    ∀ (p : (Multiplicative Z × (∀ i, T i)) →* S),
    Function.Surjective p → IsCoveringMap (p : _ → S) →
    (B₀.comap S.subtype).comap p = (⊤ : Subgroup (Multiplicative Z)).prod (Subgroup.pi Set.univ D) →
    (K₀.comap S.subtype).comap p = (⊥ : Subgroup (Multiplicative Z)).prod (Subgroup.pi Set.univ Q) →
    ∀ [ChartedSpace EB B₀] [LieGroup (Chart EB) ∞ B₀]
      [ChartedSpace EK K₀] [LieGroup (Chart EK) ∞ K₀] [CompactSpace K₀],
    (∀ l : L, ∃ b : B₀, ∃ s : S, (b : L) * (s : L) = l) →
    ∀ (m₀ : B₀ →* ↥(B₀ ⊓ K₀)) [SimplyConnectedSpace m₀.ker]
      [LocallyPathConnectedSpace m₀.ker],
    Continuous m₀ → (∀ z, m₀ (Subgroup.inclusion inf_le_left z) = z) →
    ∀ (ℓ₀ : B₀ →* Multiplicative V),
    ContMDiff (Chart EB) (Chart V) ∞ (fun x ↦ (ℓ₀ x).toAdd) →
    ℓ₀.comp (Subgroup.inclusion (show B₀ ⊓ K₀ ≤ B₀ from inf_le_left)) = 1 →
    (∀ (z : Multiplicative Z) (y : B₀), (y : L) = (p (z, 1) : L) →
      (ℓ₀ y).toAdd = (z.toAdd : V)) →
    (∀ i (x : D i) (y : B₀), (y : L) = (p (1, Pi.mulSingle i (x : T i)) : L) →
      (ℓ₀ y).toAdd = c i (ℓ i (q_D i x)).toAdd) →
    ∀ (b₀ : L → B₀) (k₀ : L → K₀),
    ContMDiff (Chart E) (Chart EB) ∞ b₀ → ContMDiff (Chart E) (Chart EK) ∞ k₀ →
    (∀ l, (b₀ l : L) * (k₀ l : L) = l) →
    ∀ (roots₀ : Finset (V →ₗ[ℝ] ℝ)),
    (∀ X : Tangent EB B₀, (∑ α ∈ roots₀, α)
      (mfderiv (Chart EB) (Chart V) (fun y ↦ (ℓ₀ y).toAdd) 1 X) =
      LinearMap.trace ℝ (Tangent EB B₀) (LieAlgebra.ad ℝ (Tangent EB B₀) X)) →
    ∀ (ν : V →ₗ[ℝ] ℂ) (ν_H : ∀ i, A i →ₗ[ℝ] ℂ),
      (∀ i, ν.comp (c i).toLinearMap = ν_H i) →
      let κ₀ := κ.comp (L.subtype.subgroupComap K)
      let δ₀ := κ₀.comp (Subgroup.inclusion (show B₀ ⊓ K₀ ≤ K₀ from inf_le_right))
      let δ i := (μ i).comp (Subgroup.inclusion (show B_H i ⊓ K_H i ≤ K_H i from inf_le_right))
      let P₀ := normalizedPrincipalSeries (Chart E) B₀ K₀ m₀ ℓ₀ δ₀ roots₀ ν
      let P i := normalizedPrincipalSeries (Chart (F i)) (B_H i) (K_H i) (m i) (ℓ i) (δ i) (roots i) (ν_H i)
      let : AddCommGroup P₀.toSubmodule := Submodule.addCommGroup (R := ℂ) P₀.toSubmodule
      let : ∀ i, AddCommGroup (P i).toSubmodule := fun i ↦ Submodule.addCommGroup (R := ℂ) (P i).toSubmodule
      IsUnitarizableDistinguishedConstituent (L := Tangent E L) P₀.toRepresentation
        (normalizedPrincipalSeriesLieAction (Chart E) B₀ K₀ m₀ ℓ₀ δ₀ roots₀ ν) κ₀ ↔
      (∀ X : Z, (ν (X : V)).re = 0) ∧
        ∀ i, IsUnitarizableDistinguishedConstituent (L := Tangent (F i) (H i))
          (P i).toRepresentation
          (normalizedPrincipalSeriesLieAction (Chart (F i)) (B_H i) (K_H i)
            (m i) (ℓ i) (δ i) (roots i) (ν_H i)) (μ i) := by
  intro M hsurj htrace S T D Q q_D B₀ K₀ p hp hcover hpB hpK
    _ _ _ _ _ hBS m₀ _ _ hm₀ hret₀ ℓ₀ hℓ₀ hℓM₀ hlog_Z hlog_H b₀ k₀ hb₀ hk₀ hBK₀ roots₀ htrace₀ ν ν_H hν
  have hν_eq : ν_H = fun i ↦ ν.comp (c i).toLinearMap := (funext hν).symm
  subst ν_H
  intro κ₀ δ₀ δ P₀ P add₀ addH
  let := add₀
  let := addH
  let : LocallyConnectedSpace L := ChartedSpace.locallyConnectedSpace E L
  let : Fact (IsOpen (S : Set L)) := ⟨isOpen_connectedComponent⟩
  let (i : ι) : LocallyConnectedSpace (H i) := ChartedSpace.locallyConnectedSpace (F i) (H i)
  let (i : ι) : Fact (IsOpen (T i : Set (H i))) := ⟨isOpen_connectedComponent⟩
  let chartT (i : ι) := openSubgroupChartedSpace (H := F i) (T i)
  let lieT (i : ι) := openSubgroupLieGroup (Chart (F i)) (T i)
  let := chartT
  let := lieT
  have hData (i : ι) := exists_connectedFactor_normalized_inducing_maps
    (B_H i) (K_H i) (m i) (hm i) (hret i) (ℓ i) (hℓ i) (hℓM i)
    (bH i) (kH i) (hbH i) (hkH i) (hBK_H i) (roots i) (hsurj i) (htrace i)
  choose cD cQ lD lQ hcmp hfin mD bD kD hmD hretComp hretD _ _
    hbD hkD _ hBK_D hℓD hℓMD _ _ _ hsurjD htraceD using hData
  let (i : ι) : ChartedSpace (J i) (D i) := cD i
  let (i : ι) : ChartedSpace (W i) (Q i) := cQ i
  let (i : ι) : LieGroup (Chart (J i)) ∞ (D i) := lD i
  let (i : ι) : LieGroup (Chart (W i)) ∞ (Q i) := lQ i
  let (i : ι) : CompactSpace (Q i) := hcmp i
  let (i : ι) : Finite ↥(D i ⊓ Q i) := hfin i
  let C := Multiplicative Z
  let B_Z : Subgroup C := ⊤
  let K_Z : Subgroup C := ⊥
  let : CompleteSpace Z := FiniteDimensional.complete ℝ Z
  let : IsTopologicalGroup C := topologicalGroup_of_lieGroup (Chart Z) ∞
  let : Fact (IsOpen (B_Z : Set C)) := ⟨isOpen_univ⟩
  let cBZ : ChartedSpace Z B_Z := openSubgroupChartedSpace B_Z
  let := cBZ
  let lBZ : LieGroup (Chart Z) ∞ B_Z := openSubgroupLieGroup (Chart Z) B_Z
  let cKZ : ChartedSpace (Fin 0 → ℝ) K_Z := ChartedSpace.ofDiscreteTopology
  obtain ⟨lKZ, hcmpZ, hfinZ, hmZ, hretZ, hbZ, hkZ, hBK_Z, hℓZ, hℓMZ, hsurjZ, htraceZ⟩ :=
    splitCentralVectorGroup_normalizedInducingData Z htr_Z
  let := lKZ
  let := hcmpZ
  let := hfinZ
  let H_F (j : Option ι) := j.elim (β := Type u) C (fun i ↦ T i)
  let E_F (j : Option ι) := j.elim (β := Type u) Z F
  let J_F (j : Option ι) := j.elim (β := Type u) Z J
  let W_F (j : Option ι) := j.elim (β := Type) (Fin 0 → ℝ) W
  let A_F (j : Option ι) := j.elim (β := Type u) Z A
  let (j : Option ι) : Group (H_F j) := by cases j <;> dsimp [H_F] <;> infer_instance
  let (j : Option ι) : TopologicalSpace (H_F j) := by cases j <;> dsimp [H_F] <;> infer_instance
  let (j : Option ι) : IsTopologicalGroup (H_F j) := by cases j <;> dsimp [H_F] <;> infer_instance
  let (j : Option ι) : T2Space (H_F j) := by cases j <;> dsimp [H_F] <;> infer_instance
  let (j : Option ι) : NormedAddCommGroup (E_F j) := by cases j <;> dsimp [E_F] <;> infer_instance
  let (j : Option ι) : NormedSpace ℝ (E_F j) := by cases j <;> dsimp [E_F] <;> infer_instance
  let (j : Option ι) : CompleteSpace (E_F j) := by cases j <;> dsimp [E_F] <;> infer_instance
  let (j : Option ι) : FiniteDimensional ℝ (E_F j) := by cases j <;> dsimp [E_F] <;> infer_instance
  let (j : Option ι) : NormedAddCommGroup (J_F j) := by cases j <;> dsimp [J_F] <;> infer_instance
  let (j : Option ι) : NormedSpace ℝ (J_F j) := by cases j <;> dsimp [J_F] <;> infer_instance
  let (j : Option ι) : FiniteDimensional ℝ (J_F j) := by cases j <;> dsimp [J_F] <;> infer_instance
  let (j : Option ι) : NormedAddCommGroup (W_F j) := by cases j <;> dsimp [W_F] <;> infer_instance
  let (j : Option ι) : NormedSpace ℝ (W_F j) := by cases j <;> dsimp [W_F] <;> infer_instance
  let (j : Option ι) : FiniteDimensional ℝ (W_F j) := by cases j <;> dsimp [W_F] <;> infer_instance
  let (j : Option ι) : NormedAddCommGroup (A_F j) := by cases j <;> dsimp [A_F] <;> infer_instance
  let (j : Option ι) : NormedSpace ℝ (A_F j) := by cases j <;> dsimp [A_F] <;> infer_instance
  let (j : Option ι) : FiniteDimensional ℝ (A_F j) := by cases j <;> dsimp [A_F] <;> infer_instance
  let chartHF (j : Option ι) : ChartedSpace (E_F j) (H_F j) := by cases j with
    | none => exact realVectorGroupChartedSpace Z
    | some i => exact chartT i
  let lieHF (j : Option ι) :
      @LieGroup ℝ _ (E_F j) _ (E_F j) _ _ (Chart (E_F j)) ∞ (H_F j) _ _ (chartHF j) := by
    cases j with
    | none => exact realVectorGroupLieGroup Z
    | some i => exact lieT i
  let B_F (j : Option ι) : Subgroup (H_F j) := Option.casesOn j B_Z D
  let K_F (j : Option ι) : Subgroup (H_F j) := Option.casesOn j K_Z Q
  let chartBF (j : Option ι) : ChartedSpace (J_F j) ↥(B_F j) := by cases j with
    | none => exact cBZ
    | some i => exact cD i
  let chartKF (j : Option ι) : ChartedSpace (W_F j) ↥(K_F j) := by cases j with
    | none => exact cKZ
    | some i => exact cQ i
  let lieBF (j : Option ι) :
      @LieGroup ℝ _ (J_F j) _ (J_F j) _ _ (Chart (J_F j)) ∞ ↥(B_F j) (B_F j).toGroup _ (chartBF j) := by
    cases j with
    | none => exact lBZ
    | some i => exact lD i
  let lieKF (j : Option ι) :
      @LieGroup ℝ _ (W_F j) _ (W_F j) _ _ (Chart (W_F j)) ∞ ↥(K_F j) (K_F j).toGroup _ (chartKF j) := by
    cases j with
    | none => exact lKZ
    | some i => exact lQ i
  let compactKF (j : Option ι) : CompactSpace ↥(K_F j) := by cases j with
    | none => exact hcmpZ
    | some i => exact hcmp i
  let finiteBFKF (j : Option ι) : Finite ↥(B_F j ⊓ K_F j) := by cases j with
    | none => exact hfinZ
    | some i => exact hfin i
  let m_F (j : Option ι) :
      @MonoidHom ↥(B_F j) ↥(B_F j ⊓ K_F j)
        (B_F j).toGroup.toMulOneClass.toMulOne (B_F j ⊓ K_F j).toGroup.toMulOneClass.toMulOne := by cases j with
    | none => exact (1 : B_Z →* ↥(B_Z ⊓ K_Z))
    | some i => exact mD i
  let b_F (j : Option ι) : H_F j → ↥(B_F j) := by cases j with
    | none => exact fun x : C ↦ ⟨x, Subgroup.mem_top x⟩
    | some i => exact bD i
  let k_F (j : Option ι) : H_F j → ↥(K_F j) := by cases j with
    | none => exact fun _ : C ↦ (1 : K_Z)
    | some i => exact kD i
  let ℓ_F (j : Option ι) :
      @MonoidHom ↥(B_F j) (Multiplicative (A_F j)) (B_F j).toGroup.toMulOneClass.toMulOne _ := by cases j with
    | none => exact B_Z.subtype
    | some i => exact (ℓ i).comp (q_D i)
  let r_F (j : Option ι) : Finset (A_F j →ₗ[ℝ] ℝ) := by cases j with
    | none => exact (∅ : Finset (Z →ₗ[ℝ] ℝ))
    | some i => exact roots i
  let c_F (j : Option ι) : A_F j →L[ℝ] V := by cases j with
    | none => exact Z.subtypeL
    | some i => exact c i
  have hm_F (j : Option ι) : Continuous (m_F j) := by cases j with
    | none => exact hmZ
    | some i => exact hmD i
  have hret_F (j : Option ι) (x : ↥(B_F j ⊓ K_F j)) :
      m_F j (Subgroup.inclusion inf_le_left x) = x := by cases j with
    | none => exact hretZ x
    | some i => exact hretD i x
  have hb_F (j : Option ι) :
      @ContMDiff ℝ _ (E_F j) _ _ (E_F j) _ (Chart (E_F j)) (H_F j) _ (chartHF j)
        (J_F j) _ _ (J_F j) _ (Chart (J_F j)) ↥(B_F j) _ (chartBF j) ∞ (b_F j) := by cases j with
    | none => exact hbZ
    | some i => exact hbD i
  have hk_F (j : Option ι) :
      @ContMDiff ℝ _ (E_F j) _ _ (E_F j) _ (Chart (E_F j)) (H_F j) _ (chartHF j)
        (W_F j) _ _ (W_F j) _ (Chart (W_F j)) ↥(K_F j) _ (chartKF j) ∞ (k_F j) := by cases j with
    | none => exact hkZ
    | some i => exact hkD i
  have hBK_F (j : Option ι) (x : H_F j) :
      (b_F j x : H_F j) * (k_F j x : H_F j) = x := by cases j with
    | none => exact hBK_Z x
    | some i => exact (hBK_D i x).1
  have hℓ_F (j : Option ι) :
      @ContMDiff ℝ _ (J_F j) _ _ (J_F j) _ (Chart (J_F j)) ↥(B_F j) _ (chartBF j)
        (A_F j) _ _ (A_F j) _ (Chart (A_F j)) (A_F j) _ _ ∞ (fun x ↦ (ℓ_F j x).toAdd) := by cases j with
    | none => exact hℓZ
    | some i => exact hℓD i
  have hℓM_F (j : Option ι) (z : ↥(B_F j ⊓ K_F j)) :
      ℓ_F j (Subgroup.inclusion inf_le_left z) = 1 := by
    cases j with
    | none => exact DFunLike.congr_fun hℓMZ z
    | some i => exact hℓMD i z
  let M_F (j : Option ι) :=
    @mfderiv ℝ _ (J_F j) _ _ (J_F j) _ (Chart (J_F j)) ↥(B_F j) _ (chartBF j)
      (A_F j) _ _ (A_F j) _ (Chart (A_F j)) (A_F j) _ _ (fun x ↦ (ℓ_F j x).toAdd)
      ⟨1, (B_F j).one_mem⟩
  have hsurj_F (j : Option ι) : Function.Surjective (M_F j) := by cases j with
    | none => exact hsurjZ
    | some i => exact hsurjD i
  let tr_F (j : Option ι) := @adjointTrace (J_F j) ↥(B_F j) _ _ _
    (B_F j).toGroup _ (chartBF j) (lieBF j)
  have htrace_F (j : Option ι) (X : J_F j) :
      (∑ α ∈ r_F j, α) (M_F j X) = tr_F j X := by
    cases j with
    | none =>
      change (∑ α ∈ (∅ : Finset (Z →ₗ[ℝ] ℝ)), α) (M_F none X) = _
      rw [Finset.sum_empty, LinearMap.zero_apply]
      exact (htraceZ X).symm
    | some i => exact htraceD i X
  obtain ⟨q, hqs, hqcover, hqB, hqK, hqZ, hqH⟩ :=
    exists_indexed_splitCenter_cover_of_binary (H := H_F) p hp hcover
      (B₀.comap S.subtype) (K₀.comap S.subtype) B_F K_F hpB hpK
  let p_B := factorProductSubgroupMap S B₀ q B_F hqB
  let singleB (j : Option ι) (x : ↥(B_F j)) :=
    @Pi.mulSingle (Option ι) (fun k ↦ ↥(B_F k))
      (fun k ↦ ⟨⟨1, (B_F k).one_mem⟩⟩) inferInstance j x
  have hlog_F (j : Option ι) (x : ↥(B_F j)) :
      (ℓ₀ (p_B (singleB j x))).toAdd = c_F j (ℓ_F j x).toAdd := by
    have hx : (p_B (singleB j x) : L) = (q (Pi.mulSingle j x.val) : L) :=
      factorProductSubgroupMap_mulSingle_coe_of_coordinate S B₀ q B_F hqB j x
    cases j with
    | none =>
      let z : C := x.val
      exact hlog_Z z (p_B (singleB none x)) (hx.trans (congrArg (fun s : S ↦ (s : L)) (hqZ z)))
    | some i =>
      let y : T i := x.val
      exact hlog_H i x (p_B (singleB (some i) x)) (hx.trans (congrArg (fun s : S ↦ (s : L)) (hqH i y)))
  have hU := @isUnitarizableDistinguishedConstituent_iff_linearLevi_of_fixed_product
    (Option ι) G E EB EK V inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance
    B K L inferInstance inferInstance inferInstance hsq κ hκ
    E_F J_F W_F H_F A_F
    inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance
    inferInstance inferInstance inferInstance chartHF lieHF inferInstance
    B_F K_F chartBF lieBF chartKF lieKF compactKF finiteBFKF m_F hm_F hret_F
    b_F k_F hb_F hk_F hBK_F ℓ_F hℓ_F (fun j ↦ MonoidHom.ext (hℓM_F j))
    r_F c_F inferInstance q hqs hqcover hqB hqK hsurj_F htrace_F
    inferInstance inferInstance inferInstance inferInstance inferInstance
    hBS m₀ inferInstance inferInstance hm₀ hret₀ ℓ₀ hℓ₀ hℓM₀ hlog_F b₀ k₀ hb₀ hk₀ hBK₀ roots₀ htrace₀ ν
  have hUZ := (splitCentralVectorGroup_normalizedPrincipalSeries_distinguished_and_unitarity_iff
    Z B_Z K_Z rfl rfl (m_F none) ν).2
  let δ_D (i : ι) := Representation.trivial ℂ ↥(D i ⊓ Q i) ℂ
  let P_D (i : ι) := normalizedPrincipalSeries (Chart (F i)) (D i) (Q i) (mD i)
    ((ℓ i).comp (q_D i)) (δ_D i) (roots i) (ν.comp (c i).toLinearMap)
  let (i : ι) : AddCommGroup (P_D i).toSubmodule :=
    Submodule.addCommGroup (R := ℂ) (P_D i).toSubmodule
  let U_D (i : ι) := IsUnitarizableDistinguishedConstituent
    (L := Tangent (F i) (T i)) (P_D i).toRepresentation
    (normalizedPrincipalSeriesLieAction (Chart (F i)) (D i) (Q i) (mD i)
      ((ℓ i).comp (q_D i)) (δ_D i) (roots i) (ν.comp (c i).toLinearMap))
    (Representation.trivial ℂ (Q i) ℂ)
  have hUH (i : ι) :
      IsUnitarizableDistinguishedConstituent (L := Tangent (F i) (H i)) (P i).toRepresentation
        (normalizedPrincipalSeriesLieAction (Chart (F i)) (B_H i) (K_H i)
          (m i) (ℓ i) (δ i) (roots i) (ν.comp (c i).toLinearMap)) (μ i) ↔ U_D i :=
    (Set.ext_iff.mp (factorComplementarySeries_eq_spherical_of_connected_inducing_maps
      (B_H i) (K_H i) (hsq_H i) (hmeet i) (m i) (hm i) (hret i) (ℓ i) (hℓ i) (bH i) (kH i)
      (fun x ↦ (hBK_H i x).1) (hbH i) (hkH i) (μ i) (hμ i) (roots i) (mD i) (hretComp i)))
        (ν.comp (c i).toLinearMap)
  refine hU.trans ⟨?_, ?_⟩
  · intro h
    refine ⟨hUZ.mp (h none), fun i ↦ (hUH i).mpr ?_⟩
    have hi := h (some i)
    change U_D i at hi
    exact hi
  · rintro ⟨hz, hh⟩ j
    cases j with
    | none => exact hUZ.mpr hz
    | some i =>
      change U_D i
      exact (hUH i).mp (hh i)

end Langlands.RealCoveringGroups
