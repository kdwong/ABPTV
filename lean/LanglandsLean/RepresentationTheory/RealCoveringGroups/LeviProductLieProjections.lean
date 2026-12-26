import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringSubgroupLieStructure
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviPrincipalSeriesPullback
import TauCeti.Geometry.Lie.AutomaticSmoothness
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! # Coordinate projections on the tangent of a finite product -/

noncomputable section

namespace Langlands.RealCoveringGroups

section

open scoped ContDiff Manifold LieGroup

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

end

open scoped ContDiff Manifold TensorProduct

variable
    {ι E H : Type*} [finι : Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    {E' H' G : ι → Type*}
    [∀ i, NormedAddCommGroup (E' i)] [∀ i, NormedSpace ℝ (E' i)] [∀ i, TopologicalSpace (H' i)]
    (I' : ∀ i, ModelWithCorners ℝ (E' i) (H' i))
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, ChartedSpace (H' i) (G i)]
    [∀ i, LieGroup (I' i) ∞ (G i)] [ChartedSpace H (∀ i, G i)] [LieGroup I ∞ (∀ i, G i)]
    (hp : ∀ i, ContMDiff I (I' i) ∞ (Pi.evalMonoidHom G i))
    (hi : ∀ i, ContMDiff (I' i) I ∞ (MonoidHom.mulSingle G i))
include hp hi

omit finι in
set_option maxHeartbeats 600000 in
/-- The differentials of coordinate projection and inclusion compose to the
identity on the same factor and to zero on distinct factors. -/
theorem factorProjectionDifferential_compositions :
    let D (i : ι) : GroupLieAlgebra I (∀ j, G j) →L[ℝ] GroupLieAlgebra (I' i) (G i) :=
      LieGroups.homLieDifferential (I := I) (J := I' i) (Pi.evalMonoidHom G i)
    let C (i : ι) : GroupLieAlgebra (I' i) (G i) →L[ℝ] GroupLieAlgebra I (∀ j, G j) :=
      LieGroups.homLieDifferential (I := I' i) (J := I) (MonoidHom.mulSingle G i)
    (∀ i Y, D i (C i Y) = Y) ∧ (∀ i j, j ≠ i → ∀ Y, D j (C i Y) = 0) := by
  intro D C
  have hcomp (i j : ι) :
      (D j).comp (C i) = LieGroups.homLieDifferential (I := I' i) (J := I' j)
        ((Pi.evalMonoidHom G j).comp (MonoidHom.mulSingle G i)) :=
    (LieGroups.homLieDifferential_comp (MonoidHom.mulSingle G i) (Pi.evalMonoidHom G j)
      (hi i) (hp j)).symm
  have hdiag (i : ι) (Y : GroupLieAlgebra (I' i) (G i)) : D i (C i Y) = Y := by
    have h := hcomp i i
    have he : (Pi.evalMonoidHom G i).comp (MonoidHom.mulSingle G i) = MonoidHom.id (G i) := by
      ext y
      exact Pi.mulSingle_eq_same i y
    rw [he, LieGroups.homLieDifferential_id] at h
    exact congrArg (fun L : GroupLieAlgebra (I' i) (G i) →L[ℝ] GroupLieAlgebra (I' i) (G i) ↦
      L Y) h
  have hoff (i j : ι) (hji : j ≠ i) (Y : GroupLieAlgebra (I' i) (G i)) :
      D j (C i Y) = 0 := by
    have h := hcomp i j
    have he : (Pi.evalMonoidHom G j).comp (MonoidHom.mulSingle G i) = 1 := by
      ext y
      exact Pi.mulSingle_eq_of_ne hji y
    rw [he] at h
    change (D j).comp (C i) = mfderiv (I' i) (I' j) (fun _ : G i ↦ (1 : G j)) 1 at h
    rw [mfderiv_const] at h
    exact congrArg (fun L : GroupLieAlgebra (I' i) (G i) →L[ℝ] GroupLieAlgebra (I' j) (G j) ↦
      L Y) h
  exact ⟨hdiag, hoff⟩

include finι

set_option maxHeartbeats 600000 in
/-- The real differentials of the actual projection maps attain every
tuple of factor tangent directions.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem surjective_realPiFactorProjections :
    Function.Surjective (fun (X : GroupLieAlgebra I (∀ j, G j)) i ↦
      LieGroups.homLieDifferential (I := I) (J := I' i) (Pi.evalMonoidHom G i) X) := by
  obtain ⟨hdiag, hoff⟩ := factorProjectionDifferential_compositions I I' hp hi
  let D (i : ι) : GroupLieAlgebra I (∀ j, G j) →L[ℝ] GroupLieAlgebra (I' i) (G i) :=
    LieGroups.homLieDifferential (I := I) (J := I' i) (Pi.evalMonoidHom G i)
  let C (i : ι) : GroupLieAlgebra (I' i) (G i) →L[ℝ] GroupLieAlgebra I (∀ j, G j) :=
    LieGroups.homLieDifferential (I := I' i) (J := I) (MonoidHom.mulSingle G i)
  intro Y
  refine ⟨∑ i, C i (Y i), funext fun j ↦ ?_⟩
  change D j (∑ i, C i (Y i)) = Y j
  rw [map_sum, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · exact hdiag j (Y j)
  · intro i _ hij
    exact hoff i j (Ne.symm hij) (Y i)

set_option maxHeartbeats 900000 in
/-- The complexified differentials of the actual coordinate projections
map onto the product of the complexified factor Lie algebras.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem surjective_complexifiedPiFactorProjections :
    let p (i : ι) : (ℂ ⊗[ℝ] GroupLieAlgebra I (∀ j, G j)) →ₗ[ℂ]
        (ℂ ⊗[ℝ] GroupLieAlgebra (I' i) (G i)) :=
      TensorProduct.AlgebraTensorModule.map (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
        (LieGroups.homLieDifferential (I := I) (J := I' i) (Pi.evalMonoidHom G i))
    Function.Surjective (fun Z i ↦ p i Z) := by
  intro p
  let L (i : ι) := GroupLieAlgebra (I' i) (G i)
  let D : GroupLieAlgebra I (∀ j, G j) →ₗ[ℝ] (∀ i, L i) :=
    LinearMap.pi (fun i ↦
      (LieGroups.homLieDifferential (I := I) (J := I' i) (Pi.evalMonoidHom G i)).toLinearMap)
  have hD : Function.Surjective D := surjective_realPiFactorProjections I I' hp hi
  let F := TensorProduct.AlgebraTensorModule.lTensor ℂ ℂ D
  have hF : Function.Surjective F := LinearMap.lTensor_surjective ℂ hD
  let e := TensorProduct.piRight ℝ ℂ ℂ L
  have he : e.toLinearMap.comp F = LinearMap.pi p := by
    apply LinearMap.restrictScalars_injective ℝ
    apply TensorProduct.ext'
    intro z x
    ext i
    simp only [LinearMap.restrictScalars_apply, LinearMap.comp_apply, F, e, D, p,
      TensorProduct.AlgebraTensorModule.lTensor_tmul, TensorProduct.piRight_apply,
      TensorProduct.piRightHom_tmul, TensorProduct.AlgebraTensorModule.map_tmul,
      LinearMap.id_apply, LinearMap.pi_apply, LinearEquiv.coe_coe, ContinuousLinearMap.coe_coe]
  change Function.Surjective (LinearMap.pi p)
  rw [← he]
  exact e.surjective.comp hF

end Langlands.RealCoveringGroups
