import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviFactorLiftGeometry
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductOfFactorLifts

/-! # Multiplication of the connected pullbacks of the Levi factors -/

noncomputable section

open LieAlgebra LieGroups RealCoveringGroup
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "Chart" E:arg => 𝓘(ℝ, E)

local instance : ENat.LEInfty (minSmoothness ℝ 3) :=
  ⟨by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
/-- For the split central group and the connected simple groups mapping to
a Levi, take the identity component of each pullback of the ambient double
cover. The canonical second projections of these connected sources multiply
to a finite central covering of the identity component of the covering Levi.
Its inducing and compact inverse images are the products of the corresponding
factor inverse images. The source above the simply connected split center
projects isomorphically to that center.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem exists_levi_covering_product_of_connected_pullbacks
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
    {F S : Option ι → Type*}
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
    (B₀ K₀ U : ∀ i, Subgroup (S i))
    [∀ i, SimplyConnectedSpace (U i)] [∀ i, LocallyPathConnectedSpace (U i)]
    (hUK : ∀ i (x : S i), ∃ u : U i, ∃ k : K₀ i, (u : S i) * (k : S i) = x)
    (hUB : ∀ i, U i ≤ B₀ i)
    (hU : ∀ i, (U i).map (g i) ≤ B) (hK : ∀ i, (K₀ i).map (g i) ≤ K)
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
    (∀ i, IsCoveringMap (s i : R i → S i) ∧ Function.Surjective (s i) ∧ Finite (s i).ker) ∧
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
          Subgroup.pi Set.univ (fun i ↦ (K₀ i).comap (s i)) := by
  classical
  intro Lg dL d p g₀ Q R s w T hdi hV
  have hp : IsCoveringMap (p : D.preimage L → L) := preimage_proj_isCoveringMap D L hD
  let : ChartedSpace E (D.preimage L) := coverPreimageChartedSpace (V := E) D L hD
  let : LieGroup (Chart E) ∞ (D.preimage L) := coverPreimage_lieGroup (V := E) D L hD
  let : ChartedSpace E (L.comap D.proj) := ‹ChartedSpace E (D.preimage L)›
  let : LieGroup (Chart E) ∞ (L.comap D.proj) := ‹LieGroup (Chart E) ∞ (D.preimage L)›
  let : Finite p.ker := proj_ker_finite (preimageCover D L)
  have hd : IsLocalDiffeomorph (Chart E) (Chart E) ∞ p :=
    coverPreimage_proj_isLocalDiffeomorph (V := E) D L hD
  have hs (i : Option ι) :
      IsCoveringMap (s i : R i → S i) ∧ Function.Surjective (s i) ∧ Finite (s i).ker :=
    connectedComponent_doubleCoverPullback_projection (E := F i) D hD (g₀ i)
      (continuous_subtype_val.comp (hg i).continuous)
  let (i : Option ι) : ChartedSpace (F i) (R i) :=
    localHomeomorphPullbackChartedSpace (V := F i) (hs i).1.isLocalHomeomorph
  let (i : Option ι) : LieGroup (Chart (F i)) ∞ (R i) :=
    localHomeomorphPullback_lieGroup (V := F i) (s i) (hs i).1.isLocalHomeomorph
  let (i : Option ι) : ConnectedSpace (R i) :=
    isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let (i : Option ι) : Finite (s i).ker := (hs i).2.2
  have hsd (i : Option ι) : IsLocalDiffeomorph (Chart (F i)) (Chart (F i)) ∞ (s i) :=
    localHomeomorphPullback_isLocalDiffeomorph (V := F i) (hs i).1.isLocalHomeomorph
  have hw (i : Option ι) : D.proj.comp (w i) = L.subtype.comp ((g i).comp (s i)) := by
    apply MonoidHom.ext
    intro x
    exact DFunLike.congr_fun (doubleCoverPullback_commutes D (g₀ i)) (x : Q i)
  have hf₀ (i : Option ι) :
      ∃ f : R i →* D.preimage L, ContMDiff (Chart (F i)) (Chart E) ∞ f ∧
        (D.preimage L).subtype.comp f = w i ∧ p.comp f = (g i).comp (s i) := by
    have hwc : Continuous (w i) :=
      (continuous_snd.comp continuous_subtype_val).comp continuous_subtype_val
    obtain ⟨f, hf, hsub, hcomp, _⟩ :=
      exists_leviFactor_lift_in_covering_preimage D hD L (g i) (hg i) (s i) (hsd i)
        (w i) hwc (hw i) (hdi i)
    exact ⟨f, hf, hsub, hcomp⟩
  choose f hf hsub hcomp using hf₀
  obtain ⟨z, ⟨_, hz, hzrange⟩, _⟩ :=
    existsUnique_covering_section_of_simplyConnected (s none) (hs none).1
  have hzs : Function.Surjective z := Set.range_eq_univ.mp
    (hzrange.trans (PreconnectedSpace.connectedComponent_eq_univ (1 : R none)))
  have hzleft : Function.LeftInverse z (s none) := by
    intro x
    obtain ⟨u, rfl⟩ := hzs x
    exact congrArg z (DFunLike.congr_fun hz u)
  have hs0 : Function.Injective (s none) := hzleft.injective
  let : IsMulTorsionFree (R none) := Function.Injective.isMulTorsionFree (s none) hs0
  have hf0 : Function.Injective (f none) := by
    intro x y hxy
    apply hs0
    apply hg0
    exact (DFunLike.congr_fun (hcomp none) x).symm.trans
      ((congrArg p hxy).trans (DFunLike.congr_fun (hcomp none) y))
  obtain ⟨hcom, q, hq, hopen, hsurj, hcover, hfinite, hcentral, _, hB, hK'⟩ :=
    exists_levi_covering_product_of_factor_squares p hp hd r hr hri j s
      (fun i ↦ (hs i).1) hsd (fun i ↦ (hs i).2.1) g hg f hf hcomp hf0 B K m hm hret
      B₀ K₀ U hUK hUB hU hK hfin hcent a b ha hb hM hM₀ hdi hV
  exact ⟨hs, ⟨hs0, (hs none).2.1⟩, f, hsub, hcomp, hcom, q, hq, hopen, hsurj,
    hcover, hfinite, hcentral, hB, hK'⟩

end Langlands.RealCoveringGroups
