import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductFactorTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviFactorSubgroupImages
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ReductiveLeviCoveringProduct

/-! # Simultaneous multiplication of lifted Levi factors -/

noncomputable section

open LieAlgebra LieGroups
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "Chart" E:arg => 𝓘(ℝ, E)

local instance : ENat.LEInfty (minSmoothness ℝ 3) :=
  ⟨by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
/-- The chosen lifts of the center and simple factor maps multiply to a
finite central covering of the identity component of the covering Levi.
The inducing and compact inverse images are the products of the actual
factor inverse images. The Cartan formula uses the actual inverse images
of the base Cartans on the Lie algebras.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem exists_levi_covering_product_of_factor_squares
    {ι E G H A : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup (Chart E) ∞ G]
    [T2Space G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [ChartedSpace E H] [LieGroup (Chart E) ∞ H] [T2Space H]
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [HasCentralRadical ℝ (GroupLieAlgebra (Chart E) H)]
    {F R S : Option ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    [∀ i, CompleteSpace (F i)] [∀ i, FiniteDimensional ℝ (F i)]
    [∀ i, Group (R i)] [∀ i, TopologicalSpace (R i)] [∀ i, IsTopologicalGroup (R i)]
    [∀ i, ChartedSpace (F i) (R i)] [∀ i, LieGroup (Chart (F i)) ∞ (R i)]
    [∀ i, T2Space (R i)] [∀ i, ConnectedSpace (R i)] [IsMulTorsionFree (R none)]
    [∀ i, Group (S i)] [∀ i, TopologicalSpace (S i)] [∀ i, IsTopologicalGroup (S i)]
    [∀ i, ChartedSpace (F i) (S i)] [∀ i, LieGroup (Chart (F i)) ∞ (S i)]
    [∀ i, T2Space (S i)]
    (p : G →* H) [Finite p.ker] (hp : IsCoveringMap (p : G → H))
    (hd : IsLocalDiffeomorph (Chart E) (Chart E) ∞ p)
    (r : H →* Aˣ) (hr : ContMDiff (Chart E) (Chart A) ∞ r) (hri : Function.Injective r)
    (j : ι ≃ {I : LieIdeal ℝ (derivedSeries ℝ (GroupLieAlgebra (Chart E) H) 1) // IsAtom I})
    (s : ∀ i, R i →* S i) [∀ i, Finite (s i).ker]
    (hsp : ∀ i, IsCoveringMap (s i : R i → S i))
    (hs : ∀ i, IsLocalDiffeomorph (Chart (F i)) (Chart (F i)) ∞ (s i))
    (hss : ∀ i, Function.Surjective (s i))
    (g : ∀ i, S i →* H) [∀ i, Finite (g i).ker]
    (hg : ∀ i, ContMDiff (Chart (F i)) (Chart E) ∞ (g i))
    (f : ∀ i, R i →* G) (hf : ∀ i, ContMDiff (Chart (F i)) (Chart E) ∞ (f i))
    (hcomm : ∀ i, p.comp (f i) = (g i).comp (s i)) (hci : Function.Injective (f none))
    (B K : Subgroup H) [DiscreteTopology ↥(B.comap p ⊓ K.comap p)]
    (m : B.comap p →* ↥(B.comap p ⊓ K.comap p)) (hm : Continuous m)
    (hret : ∀ z : ↥(B.comap p ⊓ K.comap p), m (Subgroup.inclusion inf_le_left z) = z)
    [SimplyConnectedSpace m.ker] [LocallyPathConnectedSpace m.ker]
    (D C U : ∀ i, Subgroup (S i))
    [∀ i, SimplyConnectedSpace (U i)] [∀ i, LocallyPathConnectedSpace (U i)]
    (hUC : ∀ i (x : S i), ∃ u : U i, ∃ k : C i, (u : S i) * (k : S i) = x)
    (hUD : ∀ i, U i ≤ D i)
    (hU : ∀ i, (U i).map (g i) ≤ B) (hC : ∀ i, (C i).map (g i) ≤ K)
    (hfin : ∀ i ≠ none, Finite (Subgroup.center (S i)))
    (hcent : ∀ i ≠ none, Subgroup.center (S i) ≤ C i)
    (a : LieSubalgebra ℝ (GroupLieAlgebra (Chart E) H)) [a.IsCartanSubalgebra]
    (b : ∀ i, LieSubalgebra ℝ (GroupLieAlgebra (Chart (F i)) (S i)))
    [∀ i, (b i).IsCartanSubalgebra]
    (ha : ∀ X ∈ a, ∀ Y ∈ a, ⁅X, Y⁆ = 0)
    (hb : ∀ i, b i ≤ a.comap (homLieHom (g i) (hg i)))
    (hM : B ⊓ K = Subgroup.centralizer
      (exponentialSubgroup (M := Chart E) a.toSubmodule : Set H) ⊓ K)
    (hM' : ∀ i, D i ⊓ C i = Subgroup.centralizer
      (exponentialSubgroup (M := Chart (F i)) (b i).toSubmodule : Set (S i)) ⊓ C i) :
    let L := GroupLieAlgebra (Chart E) H
    let dL := derivedSeries ℝ L 1
    let d (i : Option ι) := homLieHom (g i) (hg i)
    let a' := a.comap (homLieHom p hd.contMDiff)
    let b' (i : Option ι) := (b i).comap (homLieHom (s i) (hs i).contMDiff)
    let T := Subgroup.connectedComponentOfOne G
    (∀ i, Function.Injective (d i)) →
    (∀ i, (d i).toLinearMap.range = i.elim (center ℝ L).toSubmodule
      (fun k ↦ (j k).val.toSubmodule.map dL.incl.toLinearMap)) →
    ∃ (hc : Pairwise fun i k ↦ ∀ x y, Commute (f i x) (f k y)) (q : (∀ i, R i) →* T),
      T.subtype.comp q = MonoidHom.noncommPiCoprod f hc ∧
      IsOpen (T : Set G) ∧ Function.Surjective q ∧ IsCoveringMap (q : (∀ i, R i) → T) ∧
      Finite q.ker ∧ q.ker ≤ Subgroup.center (∀ i, R i) ∧
      (Subgroup.pi Set.univ (fun i ↦ exponentialSubgroup (M := Chart (F i))
        (b' i).toSubmodule)).map (T.subtype.comp q) =
        exponentialSubgroup (M := Chart E) a'.toSubmodule ∧
      ((B.comap p).comap T.subtype).comap q =
        Subgroup.pi Set.univ (fun i ↦ (D i).comap (s i)) ∧
      ((K.comap p).comap T.subtype).comap q =
        Subgroup.pi Set.univ (fun i ↦ (C i).comap (s i)) := by
  classical
  intro L dL d a' b' T hdi hV
  let dp := homLieHom p hd.contMDiff
  let ds (i : Option ι) := homLieHom (s i) (hs i).contMDiff
  let df (i : Option ι) := homLieHom (f i) (hf i)
  have hpbij : Function.Bijective dp :=
    ((hd (1 : G)).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hsbij (i : Option ι) : Function.Bijective (ds i) :=
    (((hs i) (1 : R i)).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hdf (i : Option ι) : Function.Injective (df i) ∧
      (df i).toLinearMap.range = ((d i).toLinearMap.range).comap dp.toLinearMap :=
    homLieDifferential_injective_and_range_of_factor_lift (s i) p (g i) (f i) (hs i).contMDiff
      hd.contMDiff (hg i) (hf i) (hcomm i) (hsbij i) hpbij.injective (hdi i)
  have hBcap := (leviFactor_cartan_geometry_of_covering p hd a B K hM).2.2
  have hDcap i := leviFactor_cartan_geometry_of_covering (s i) (hs i) (b i) (D i) (C i) (hM' i)
  let (i : Option ι) : (b' i).IsCartanSubalgebra := (hDcap i).1
  have ha' : ∀ X ∈ a', ∀ Y ∈ a', ⁅X, Y⁆ = 0 := by
    intro X hX Y hY
    apply hpbij.injective
    rw [dp.map_lie, map_zero]
    exact ha _ hX _ hY
  have hb' (i : Option ι) : b' i ≤ a'.comap (df i) :=
    leviFactor_cartan_comap_le_of_lift (g i) (hg i) (s i) (hs i).contMDiff p hd.contMDiff
      (f i) (hf i) (hcomm i) (b i) a (hb i)
  have hpositive i := exists_connected_positive_factor_of_covering (s i) (hsp i)
    (U i) (C i) (hUC i)
  choose U' hU' hproj hfactor using hpositive
  let (i : Option ι) : ConnectedSpace (U' i) := hU' i
  have hUbase (i : Option ι) {x : R i} (hx : x ∈ U' i) : s i x ∈ U i := by
    rw [← hproj i]
    exact Subgroup.mem_map_of_mem (s i) hx
  have hU'B (i : Option ι) (x : U' i) : f i x ∈ B.comap p := by
    change p (f i x) ∈ B
    rw [show p (f i x) = g i (s i x) from DFunLike.congr_fun (hcomm i) (x : R i)]
    exact hU i (Subgroup.mem_map_of_mem (g i) (hUbase i x.property))
  have hC'K (i : Option ι) (x : (C i).comap (s i)) : f i x ∈ K.comap p := by
    change p (f i x) ∈ K
    rw [show p (f i x) = g i (s i x) from DFunLike.congr_fun (hcomm i) (x : R i)]
    exact hC i (Subgroup.mem_map_of_mem (g i) x.property)
  have hcenter (i : Option ι) (hi : i ≠ none) :
      Subgroup.center (R i) ≤ (C i).comap (s i) := by
    intro x hx
    apply hcent i hi
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain ⟨z, rfl⟩ := hss i y
    rw [← map_mul, ← map_mul, (Subgroup.mem_center_iff.mp hx) z]
  have hfinite (i : Option ι) (hi : i ≠ none) : Finite (Subgroup.center (R i)) := by
    let : Finite (Subgroup.center (S i)) := hfin i hi
    exact finite_center_of_surjective_finite_ker (s i) (hss i)
  exact exists_levi_covering_product_of_base_simpleIdeals p hp hd r hr hri j f hf
    (fun i ↦ finite_ker_of_factor_lift (s i) p (g i) (f i) (hcomm i)) hci hfinite
    (B.comap p) (K.comap p) m hm hret (fun i ↦ (D i).comap (s i)) (fun i ↦ (C i).comap (s i)) U'
    hfactor (fun i _ hx ↦ hUD i (hUbase i hx)) hU'B hC'K hcenter a' b' ha'
    (fun i ↦ (hdf i).1) (fun i ↦ (hdf i).2.trans (congrArg (Submodule.comap dp.toLinearMap) (hV i)))
    (fun i _ hx ↦ hb' i hx) (fun i ↦ (hDcap i).2.2) hBcap

end Langlands.RealCoveringGroups
