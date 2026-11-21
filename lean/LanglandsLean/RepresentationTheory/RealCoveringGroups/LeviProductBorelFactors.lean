import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviConnectedProductCover
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviFactorInducingData
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductBorelLogarithms

/-! # Simultaneous inducing data on the Levi covering product -/

noncomputable section

open LieAlgebra LieGroups RealCoveringGroup
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "Chart" E:arg => 𝓘(ℝ, E)

local instance : ENat.LEInfty (minSmoothness ℝ 3) :=
  ⟨by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
/-- For base Levi factor maps with their smooth Borel and compact factors,
the product of the connected pullbacks is the finite central covering of
the covering Levi identity component. The same factor inverse images that
occur in the product are smooth inducing and compact subgroups, with
Cartan retractions having simply connected kernels. On each full
simple-factor pullback the corresponding inverse images of these same
subgroups carry the inducing data for the full factor.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem exists_levi_covering_product_of_borel_factorizations
    {ι E G V A : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [T2Space V]
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (D : AlgebraicDoubleCover G V) (hD : IsTopologicalDoubleCover D)
    (L : Subgroup G) [ChartedSpace E L] [LieGroup (Chart E) ∞ L]
    [HasCentralRadical ℝ (GroupLieAlgebra (Chart E) L)]
    (r : L →* Aˣ) (hr : ContMDiff (Chart E) (Chart A) ∞ r) (hri : Function.Injective r)
    (j : ι ≃ {I : LieIdeal ℝ (derivedSeries ℝ (GroupLieAlgebra (Chart E) L) 1) // IsAtom I})
    {F J W S : Option ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    [∀ i, CompleteSpace (F i)] [∀ i, FiniteDimensional ℝ (F i)]
    [∀ i, Group (S i)] [∀ i, TopologicalSpace (S i)] [∀ i, IsTopologicalGroup (S i)]
    [∀ i, ChartedSpace (F i) (S i)] [∀ i, LieGroup (Chart (F i)) ∞ (S i)]
    [∀ i, T2Space (S i)] [∀ i, ConnectedSpace (S i)]
    [SimplyConnectedSpace (S none)] [LocallyPathConnectedSpace (S none)] [IsMulTorsionFree (S none)]
    (g : ∀ i, S i →* L) [∀ i, Finite (g i).ker]
    (hg : ∀ i, ContMDiff (Chart (F i)) (Chart E) ∞ (g i))
    (hg0 : Function.Injective (g none))
    (B K : Subgroup L)
    [DiscreteTopology ↥(B.comap (D.proj.subgroupComap L) ⊓ K.comap (D.proj.subgroupComap L))]
    (m : B.comap (D.proj.subgroupComap L) →*
      ↥(B.comap (D.proj.subgroupComap L) ⊓ K.comap (D.proj.subgroupComap L)))
    (hm : Continuous m) (hret : ∀ z, m (Subgroup.inclusion inf_le_left z) = z)
    [SimplyConnectedSpace m.ker] [LocallyPathConnectedSpace m.ker]
    (B₀ K₀ : ∀ i, Subgroup (S i))
    [∀ i, NormedAddCommGroup (J i)] [∀ i, NormedSpace ℝ (J i)]
    [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]
    [∀ i, ChartedSpace (J i) (B₀ i)] [∀ i, LieGroup (Chart (J i)) ∞ (B₀ i)]
    [∀ i, ChartedSpace (W i) (K₀ i)] [∀ i, LieGroup (Chart (W i)) ∞ (K₀ i)]
    [∀ i, CompactSpace (K₀ i)] [∀ i, DiscreteTopology ↥(B₀ i ⊓ K₀ i)]
    (m₀ : ∀ i, B₀ i →* ↥(B₀ i ⊓ K₀ i)) (hm₀ : ∀ i, Continuous (m₀ i))
    (hr₀ : ∀ i (z : ↥(B₀ i ⊓ K₀ i)), m₀ i (Subgroup.inclusion inf_le_left z) = z)
    [∀ i, SimplyConnectedSpace (m₀ i).ker] [∀ i, LocallyPathConnectedSpace (m₀ i).ker]
    (b₀ : ∀ i, S i → B₀ i) (k₀ : ∀ i, S i → K₀ i)
    (hb₀ : ∀ i, ContMDiff (Chart (F i)) (Chart (J i)) ∞ (b₀ i))
    (hk₀ : ∀ i, ContMDiff (Chart (F i)) (Chart (W i)) ∞ (k₀ i))
    (hBK : ∀ i (x : S i), (b₀ i x : S i) * (k₀ i x : S i) = x ∧ m₀ i (b₀ i x) = 1)
    (hU : ∀ i, ((m₀ i).ker.map (B₀ i).subtype).map (g i) ≤ B)
    (hK : ∀ i, (K₀ i).map (g i) ≤ K)
    (hfin : ∀ i ≠ none, Finite (Subgroup.center (S i)))
    (hcent : ∀ i ≠ none, Subgroup.center (S i) ≤ K₀ i)
    (a : LieSubalgebra ℝ (GroupLieAlgebra (Chart E) L)) [a.IsCartanSubalgebra]
    (b : ∀ i, LieSubalgebra ℝ (GroupLieAlgebra (Chart (F i)) (S i)))
    [∀ i, (b i).IsCartanSubalgebra]
    (ha : ∀ X ∈ a, ∀ Y ∈ a, ⁅X, Y⁆ = 0)
    (hb : ∀ i, b i ≤ a.comap (homLieHom (g i) (hg i)))
    (hM : B ⊓ K = Subgroup.centralizer
      (exponentialSubgroup (M := Chart E) a.toSubmodule : Set L) ⊓ K)
    (hM₀ : ∀ i, B₀ i ⊓ K₀ i = Subgroup.centralizer
      (exponentialSubgroup (M := Chart (F i)) (b i).toSubmodule : Set (S i)) ⊓ K₀ i) :
    let Lg := GroupLieAlgebra (Chart E) L
    let dL := derivedSeries ℝ Lg 1
    let d (i : Option ι) := homLieHom (g i) (hg i)
    let p := D.proj.subgroupComap L
    let g₀ (i : Option ι) := L.subtype.comp (g i)
    let Q (i : Option ι) := doubleCoverPullbackSubgroup D (g₀ i)
    let R (i : Option ι) := Subgroup.connectedComponentOfOne (Q i)
    let s (i : Option ι) := (doubleCoverPullback D (g₀ i)).proj.comp (R i).subtype
    let w (i : Option ι) := (doubleCoverPullbackToTotal D (g₀ i)).comp (R i).subtype
    let T := Subgroup.connectedComponentOfOne (D.preimage L)
    (∀ i, Function.Injective (d i)) →
    (∀ i, (d i).toLinearMap.range = i.elim (center ℝ Lg).toSubmodule
      (fun k ↦ (j k).val.toSubmodule.map dL.incl.toLinearMap)) →
    ∃ hs : ∀ i, IsCoveringMap (s i : R i → S i) ∧ Function.Surjective (s i) ∧ Finite (s i).ker,
    Function.Bijective (s none) ∧
    ∃ f : ∀ i, R i →* D.preimage L,
      (∀ i, (D.preimage L).subtype.comp (f i) = w i) ∧
      (∀ i, p.comp (f i) = (g i).comp (s i)) ∧
      ∃ (hcom : Pairwise fun i k ↦ ∀ x y, Commute (f i x) (f k y)) (q : (∀ i, R i) →* T),
        T.subtype.comp q = MonoidHom.noncommPiCoprod f hcom ∧
        IsOpen (T : Set (D.preimage L)) ∧ Function.Surjective q ∧
        IsCoveringMap (q : (∀ i, R i) → T) ∧ Finite q.ker ∧
        q.ker ≤ Subgroup.center (∀ i, R i) ∧
        ((B.comap p).comap T.subtype).comap q =
          Subgroup.pi Set.univ (fun i ↦ (B₀ i).comap (s i)) ∧
        ((K.comap p).comap T.subtype).comap q =
          Subgroup.pi Set.univ (fun i ↦ (K₀ i).comap (s i)) ∧
        (∀ i,
          let Bi := (B₀ i).comap (s i)
          let Ki := (K₀ i).comap (s i)
          let hBi := ((hs i).1.restrictPreimage (B₀ i : Set (S i))).isLocalHomeomorph
          let hKi := ((hs i).1.restrictPreimage (K₀ i : Set (S i))).isLocalHomeomorph
          letI : ChartedSpace (F i) (R i) :=
            localHomeomorphPullbackChartedSpace (V := F i) (hs i).1.isLocalHomeomorph
          letI : ChartedSpace (J i) Bi :=
            localHomeomorphPullbackChartedSpace (V := J i) hBi
          letI : ChartedSpace (W i) Ki :=
            localHomeomorphPullbackChartedSpace (V := W i) hKi
          let pM : ↥(Bi ⊓ Ki) →* ↥(B₀ i ⊓ K₀ i) := (s i).subgroupComap (B₀ i ⊓ K₀ i)
          LieGroup (Chart (F i)) ∞ (R i) ∧ LieGroup (Chart (J i)) ∞ Bi ∧
          LieGroup (Chart (W i)) ∞ Ki ∧ CompactSpace Ki ∧ DiscreteTopology ↥(Bi ⊓ Ki) ∧
          ∃ (mi : Bi →* ↥(Bi ⊓ Ki)) (bi : R i → Bi) (ki : R i → Ki),
            Continuous mi ∧
            (∀ z : ↥(Bi ⊓ Ki), mi (Subgroup.inclusion inf_le_left z) = z) ∧
            pM.comp mi = (m₀ i).comp ((s i).subgroupComap (B₀ i)) ∧
            SimplyConnectedSpace mi.ker ∧ LocallyPathConnectedSpace mi.ker ∧
            ContMDiff (Chart (F i)) (Chart (J i)) ∞ bi ∧
            ContMDiff (Chart (F i)) (Chart (W i)) ∞ ki ∧
            (∀ x, (bi x : R i) * (ki x : R i) = x)) ∧
        (∀ j : ι,
          let i := some j
          let Dᵢ := doubleCoverPullback D (g₀ i)
          let hDᵢ := isTopologicalDoubleCover_doubleCoverPullback D (g₀ i) hD
            (continuous_subtype_val.comp (hg i).continuous)
          let Bᵢ := Dᵢ.preimage (B₀ i)
          let Kᵢ := Dᵢ.preimage (K₀ i)
          let hBᵢ := (hDᵢ.restrictPreimage (B₀ i : Set (S i))).isLocalHomeomorph
          let hKᵢ := (hDᵢ.restrictPreimage (K₀ i : Set (S i))).isLocalHomeomorph
          letI : ChartedSpace (F i) (Q i) :=
            localHomeomorphPullbackChartedSpace (V := F i) hDᵢ.isLocalHomeomorph
          letI : ChartedSpace (J i) Bᵢ :=
            localHomeomorphPullbackChartedSpace (V := J i) hBᵢ
          letI : ChartedSpace (W i) Kᵢ :=
            localHomeomorphPullbackChartedSpace (V := W i) hKᵢ
          let pM : ↥(Bᵢ ⊓ Kᵢ) →* ↥(B₀ i ⊓ K₀ i) := Dᵢ.proj.subgroupComap (B₀ i ⊓ K₀ i)
          B.comap (g i) = B₀ i ∧ K.comap (g i) = K₀ i ∧
          LieGroup (Chart (F i)) ∞ (Q i) ∧ LieGroup (Chart (J i)) ∞ Bᵢ ∧
          LieGroup (Chart (W i)) ∞ Kᵢ ∧ CompactSpace Kᵢ ∧ DiscreteTopology ↥(Bᵢ ⊓ Kᵢ) ∧
          ∃ (mi : Bᵢ →* ↥(Bᵢ ⊓ Kᵢ)) (bi : Q i → Bᵢ) (ki : Q i → Kᵢ),
            Continuous mi ∧
            (∀ z : ↥(Bᵢ ⊓ Kᵢ), mi (Subgroup.inclusion inf_le_left z) = z) ∧
            pM.comp mi = (m₀ i).comp (Dᵢ.proj.subgroupComap (B₀ i)) ∧
            SimplyConnectedSpace mi.ker ∧ LocallyPathConnectedSpace mi.ker ∧
            ContMDiff (Chart (F i)) (Chart (J i)) ∞ bi ∧
            ContMDiff (Chart (F i)) (Chart (W i)) ∞ ki ∧
            (∀ x, (bi x : Q i) * (ki x : Q i) = x)) := by
  classical
  intro Lg dL d p g₀ Q R s w T hdi hV
  let U (i : Option ι) := (m₀ i).ker.map (B₀ i).subtype
  have htop (i : Option ι) :
      SimplyConnectedSpace (U i) ∧ LocallyPathConnectedSpace (U i) ∧ U i ≤ B₀ i :=
    inducing_retraction_kernel_image_topology (B₀ i) (m₀ i)
  let (i : Option ι) : SimplyConnectedSpace (U i) := (htop i).1
  let (i : Option ι) : LocallyPathConnectedSpace (U i) := (htop i).2.1
  have hUK (i : Option ι) (x : S i) : ∃ u : U i, ∃ k : K₀ i, (u : S i) * (k : S i) = x :=
    ⟨⟨b₀ i x, b₀ i x, (hBK i x).2, rfl⟩, k₀ i x, (hBK i x).1⟩
  obtain ⟨hs, hs0, f, hsub, hcomp, hcom, q, hq, hopen, hsurj, hcover, hfinite, hcentral, hB, hK'⟩ :=
    exists_levi_covering_product_of_connected_pullbacks D hD L r hr hri j g hg hg0 B K m hm hret
      B₀ K₀ U hUK (fun i ↦ (htop i).2.2) hU hK hfin hcent a b ha hb hM hM₀ hdi hV
  refine ⟨hs, hs0, f, hsub, hcomp, hcom, q, hq, hopen, hsurj, hcover, hfinite, hcentral, hB, hK', ?_, ?_⟩
  · intro i
    let : Finite (s i).ker := (hs i).2.2
    exact exists_leviFactor_inducing_data_of_covering (s i) (hs i).1 (hs i).2.1
      (B₀ i) (K₀ i) (m₀ i) (hm₀ i) (hr₀ i) (b₀ i) (k₀ i) (hb₀ i) (hk₀ i) (hBK i)
  · intro j i Dᵢ hDᵢ Bᵢ Kᵢ hBᵢ hKᵢ
    let : Finite Dᵢ.proj.ker := proj_ker_finite Dᵢ
    have hbaseB := factorSubgroups_eq_comap_of_product_covering p T B B₀ s
      (fun i ↦ (hs i).2.1) g f hcomp hcom q hq hB i
    have hbaseK := factorSubgroups_eq_comap_of_product_covering p T K K₀ s
      (fun i ↦ (hs i).2.1) g f hcomp hcom q hq hK' i
    exact ⟨hbaseB, hbaseK,
      exists_leviFactor_inducing_data_of_covering Dᵢ.proj hDᵢ Dᵢ.surjective
        (B₀ i) (K₀ i) (m₀ i) (hm₀ i) (hr₀ i) (b₀ i) (k₀ i) (hb₀ i) (hk₀ i) (hBK i)⟩

end Langlands.RealCoveringGroups
