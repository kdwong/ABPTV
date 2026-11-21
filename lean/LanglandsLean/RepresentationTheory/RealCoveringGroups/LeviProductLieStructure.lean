import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringSubgroupLieStructure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviPrincipalSeriesPullback
import TauCeti.Geometry.Lie.AutomaticSmoothness
import Mathlib.GroupTheory.NoncommPiCoprod

/-! # Smooth coordinates on the finite covering product of Levi factors -/

noncomputable section

open scoped ContDiff Manifold LieGroup

namespace Langlands.RealCoveringGroups

attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup

/-- The finite covering product with the Lie structure pulled back along
its multiplication map has smooth projections and factor inclusions.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem factorProduct_smooth_coordinates_of_localHomeomorph
    {ι E G : Type*} [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    {E' G' : ι → Type*} [∀ i, NormedAddCommGroup (E' i)] [∀ i, NormedSpace ℝ (E' i)]
    [∀ i, FiniteDimensional ℝ (E' i)]
    [∀ i, Group (G' i)] [∀ i, TopologicalSpace (G' i)] [∀ i, IsTopologicalGroup (G' i)]
    [∀ i, ChartedSpace (E' i) (G' i)] [∀ i, LieGroup 𝓘(ℝ, E' i) ∞ (G' i)]
    (q : (∀ i, G' i) →* G) (hq : IsLocalHomeomorph (q : (∀ i, G' i) → G)) :
    let := localHomeomorphPullbackChartedSpace (V := E) hq
    let := localHomeomorphPullback_lieGroup (V := E) q hq
    IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ q ∧
      (∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E' i) ∞ (Pi.evalMonoidHom G' i)) ∧
      ∀ i, ContMDiff 𝓘(ℝ, E' i) 𝓘(ℝ, E) ∞ (MonoidHom.mulSingle G' i) := by
  intro chart hLie
  let := chart
  let := hLie
  refine ⟨localHomeomorphPullback_isLocalDiffeomorph (V := E) hq, ?_, ?_⟩
  · intro i
    exact TauCeti.Lie.contMDiff_of_continuous_monoidHom (Pi.evalMonoidHom G' i)
      (continuous_apply i)
  · intro i
    exact TauCeti.Lie.contMDiff_of_continuous_monoidHom (MonoidHom.mulSingle G' i)
      (continuous_mulSingle i)

set_option backward.isDefEq.respectTransparency false in
/-- For a finite product with smooth coordinate inclusions, smooth
factor maps combine to a smooth map into the prescribed product.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem contMDiff_pi_of_factorInclusions
    {ι E H F J X : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace J]
    (IX : ModelWithCorners ℝ F J)
    [TopologicalSpace X] [ChartedSpace J X]
    {E' H' G : ι → Type*}
    [∀ i, NormedAddCommGroup (E' i)] [∀ i, NormedSpace ℝ (E' i)]
    [∀ i, TopologicalSpace (H' i)] (I' : ∀ i, ModelWithCorners ℝ (E' i) (H' i))
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, ChartedSpace (H' i) (G i)]
    [ChartedSpace H (∀ i, G i)] [LieGroup I ∞ (∀ i, G i)]
    (hinc : ∀ i, ContMDiff (I' i) I ∞ (MonoidHom.mulSingle G i))
    (f : ∀ i, X → G i) (hf : ∀ i, ContMDiff IX (I' i) ∞ (f i)) :
    ContMDiff IX I ∞ (fun x i ↦ f i x) := by
  let inc := MonoidHom.mulSingle G
  have hc : Pairwise fun i j ↦ ∀ x y, Commute (inc i x) (inc j y) :=
    fun _ _ hij x y ↦ Pi.mulSingle_commute hij x y
  have hm : MonoidHom.noncommPiCoprod inc hc = MonoidHom.id (∀ i, G i) := by
    apply MonoidHom.pi_ext
    intro i x
    rw [MonoidHom.noncommPiCoprod_mulSingle]
    rfl
  have hs (s : Finset ι) : ContMDiff IX I ∞ (fun x ↦
      s.noncommProd (fun i ↦ inc i (f i x)) (fun i _ j _ hij ↦ hc hij _ _)) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.noncommProd_empty] using contMDiff_const
    | insert i s hi ih =>
      simp only [Finset.noncommProd_insert_of_notMem _ _ _ _ hi]
      have hfi : ContMDiff IX I ∞ (fun x : X ↦ inc i (f i x)) :=
        (hinc i).comp (hf i)
      exact hfi.mul ih
  have h := hs Finset.univ
  change ContMDiff IX I ∞ (fun x ↦ MonoidHom.noncommPiCoprod inc hc (fun i ↦ f i x)) at h
  rw [hm] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- In the Lie structures pulled back along the covering and its subgroup
restriction, both the subgroup product inclusion and the tuple of smooth
factor maps are smooth. The same structures give the smooth coordinates
of the subgroup product.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem covering_product_subgroup_smooth_factor_maps
    {ι E ED G : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup ED] [NormedSpace ℝ ED] [FiniteDimensional ℝ ED]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    {E' ED' G' : ι → Type*}
    [∀ i, NormedAddCommGroup (E' i)] [∀ i, NormedSpace ℝ (E' i)]
    [∀ i, FiniteDimensional ℝ (E' i)]
    [∀ i, NormedAddCommGroup (ED' i)] [∀ i, NormedSpace ℝ (ED' i)]
    [∀ i, FiniteDimensional ℝ (ED' i)]
    [∀ i, Group (G' i)] [∀ i, TopologicalSpace (G' i)] [∀ i, IsTopologicalGroup (G' i)]
    [∀ i, ChartedSpace (E' i) (G' i)] [∀ i, LieGroup 𝓘(ℝ, E' i) ∞ (G' i)]
    (S D : Subgroup G) [hS : Fact (IsOpen (S : Set G))]
    [ChartedSpace ED D] [LieGroup 𝓘(ℝ, ED) ∞ D]
    (p : (∀ i, G' i) →* S) (hp : IsCoveringMap (p : (∀ i, G' i) → S))
    (D' : ∀ i, Subgroup (G' i))
    [∀ i, ChartedSpace (ED' i) (D' i)] [∀ i, LieGroup 𝓘(ℝ, ED' i) ∞ (D' i)]
    (hD : (D.comap S.subtype).comap p = Subgroup.pi Set.univ D')
    (f : ∀ i, G' i → D' i) (hf : ∀ i, ContMDiff 𝓘(ℝ, E' i) 𝓘(ℝ, ED' i) ∞ (f i)) :
    let P := factorProductSubgroupMap S D p D' hD
    let hP := isLocalHomeomorph_factorProductSubgroupMap S D p D' hD hS.out hp
    let := localHomeomorphPullbackChartedSpace (V := E) hp.isLocalHomeomorph
    let := localHomeomorphPullback_lieGroup (V := E) p hp.isLocalHomeomorph
    let := localHomeomorphPullbackChartedSpace (V := ED) hP
    let := localHomeomorphPullback_lieGroup (V := ED) P hP
    IsLocalDiffeomorph 𝓘(ℝ, ED) 𝓘(ℝ, ED) ∞ P ∧
      (∀ i, ContMDiff 𝓘(ℝ, ED) 𝓘(ℝ, ED' i) ∞ (Pi.evalMonoidHom (fun i ↦ ↥(D' i)) i)) ∧
      (∀ i, ContMDiff 𝓘(ℝ, ED' i) 𝓘(ℝ, ED) ∞ (MonoidHom.mulSingle (fun i ↦ ↥(D' i)) i)) ∧
      ContMDiff 𝓘(ℝ, ED) 𝓘(ℝ, E) ∞ (MonoidHom.piMap fun i ↦ (D' i).subtype) ∧
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ED) ∞ (fun (g : ∀ i, G' i) i ↦ f i (g i)) := by
  intro P hP CG LG CD LD
  let := CG
  let := LG
  let := CD
  let := LD
  obtain ⟨_, hproj, _⟩ := factorProduct_smooth_coordinates_of_localHomeomorph
    (E := E) (E' := E') p hp.isLocalHomeomorph
  obtain ⟨hdP, hprojD, hincD⟩ := factorProduct_smooth_coordinates_of_localHomeomorph
    (E := ED) (E' := ED') P hP
  refine ⟨hdP, hprojD, hincD, ?_, ?_⟩
  · apply TauCeti.Lie.contMDiff_of_continuous_monoidHom
    exact continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i)
  · apply contMDiff_pi_of_factorInclusions 𝓘(ℝ, ED) 𝓘(ℝ, E) (fun i ↦ 𝓘(ℝ, ED' i))
      hincD
    exact fun i ↦ (hf i).comp (hproj i)

end Langlands.RealCoveringGroups
