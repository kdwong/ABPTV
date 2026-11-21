import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactIdentityImageAtlas
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationProjectionDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringDifferential

/-! # The actual compact identity subgroup of the real identity component -/

noncomputable section

open LieGroups Topology
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] openSubgroupChartedSpace openSubgroupLieGroup

private instance compactIdentityReferenceRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6200000 in
/-- The actual image of the compact identity component in the ambient
identity component has the original compact differential range and
contains each specified rotation with its unchanged ambient tangent.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem exists_compactIdentity_range_in_ambientIdentity
    {G E V ι : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (K : Subgroup G) [ChartedSpace V K] [LieGroup 𝓘(ℝ, V) ∞ K] [CompactSpace K]
    (hK : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ K.subtype)
    (rot : ι → ℝ → K) (hr : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, V) ∞ (rot i))
    (h₀ : ∀ i, rot i 0 = 1) (hm : ∀ i s t, rot i (s + t) = rot i s * rot i t) :
    let I := 𝓘(ℝ, E)
    let J := 𝓘(ℝ, V)
    let C := Subgroup.connectedComponentOfOne G
    letI : IsTopologicalGroup K := topologicalGroup_of_lieGroup J ∞
    let K₀ := Subgroup.connectedComponentOfOne K
    letI : LocallyConnectedSpace G := ChartedSpace.locallyConnectedSpace E G
    letI : Fact (IsOpen (C : Set G)) := ⟨isOpen_connectedComponent⟩
    ∃ (j : K₀ →* C),
      (∀ k, (j k).val = k.val.val) ∧
      let L := j.range
      ∃ (s : ChartedSpace V L),
        letI := s
        ∃ (hLie : LieGroup J ∞ L) (hLc : CompactSpace L) (hLn : ConnectedSpace L),
          letI := hLie
          letI := hLc
          letI := hLn
          ContMDiff J I ∞ L.subtype ∧
          (∀ X : GroupLieAlgebra I C,
            X ∈ (homLieDifferential (I := J) (J := I) L.subtype).toLinearMap.range ↔
              homLieDifferential (I := I) (J := I) C.subtype X ∈
                (homLieDifferential (I := J) (J := I) K.subtype).toLinearMap.range) ∧
          ∃ (γ : ι → ℝ → L) (hγ₀ : ∀ i, γ i 0 = 1),
            (∀ i, ContMDiff 𝓘(ℝ, ℝ) J ∞ (γ i)) ∧ (∀ i s t, γ i (s + t) = γ i s * γ i t) ∧
            (∀ i t, (γ i t).val.val = (rot i t).val) ∧
            (∀ i, homLieDifferential (I := I) (J := I) C.subtype
              (homLieDifferential (I := J) (J := I) L.subtype (rootCompactGenerator (I := J) (γ i) (hγ₀ i))) =
                mfderiv 𝓘(ℝ, ℝ) I (fun t ↦ K.subtype (rot i t)) 0 (1 : ℝ)) := by
  classical
  intro I J C K₀
  letI : IsTopologicalGroup K := topologicalGroup_of_lieGroup J ∞
  letI : LocallyConnectedSpace G := ChartedSpace.locallyConnectedSpace E G
  letI : Fact (IsOpen (C : Set G)) := ⟨isOpen_connectedComponent⟩
  letI : LocallyConnectedSpace K := ChartedSpace.locallyConnectedSpace V K
  letI : Fact (IsOpen (K₀ : Set K)) := ⟨isOpen_connectedComponent⟩
  letI : CompactSpace K₀ := isCompact_iff_compactSpace.mp isClosed_connectedComponent.isCompact
  letI : ConnectedSpace K₀ := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let j := (K.subtype.comp K₀.subtype).codRestrict C (fun k ↦ by
    have h := continuous_subtype_val.mapsTo_connectedComponent (1 : K) k.property
    exact h)
  let L := j.range
  let e : K₀ ≃* L := MulEquiv.ofBijective j.rangeRestrict
    ⟨MonoidHom.rangeRestrict_injective_iff.mpr (fun _ _ h ↦
      Subtype.ext (Subtype.ext (congrArg (fun x : C ↦ (x : G)) h))), j.rangeRestrict_surjective⟩
  have he : Continuous e :=
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  obtain ⟨c, hLie, heS, heI⟩ := exists_lieGroup_chartedSpace_of_compact_mulEquiv (I := J) e he
  letI : ChartedSpace V L := c
  letI : LieGroup J ∞ L := hLie
  letI : CompactSpace L := e.surjective.compactSpace he
  letI : ConnectedSpace L := e.surjective.connectedSpace he
  let f := K₀.subtype.comp e.symm.toMonoidHom
  have hf : ContMDiff J J ∞ f :=
    (contMDiff_subtype_val (U := (⟨(K₀ : Set K), isOpen_connectedComponent⟩ :
      TopologicalSpace.Opens K))).comp heI
  have hF : C.subtype.comp L.subtype = K.subtype.comp f := by
    apply MonoidHom.ext
    intro x
    have h := congrArg (fun y : L ↦ y.val.val) (e.apply_symm_apply x)
    exact h.symm
  let OC : TopologicalSpace.Opens G := ⟨(C : Set G), isOpen_connectedComponent⟩
  have hCL : IsLocalDiffeomorph I I ∞ (C.subtype : C → G) :=
    TauCeti.isLocalDiffeomorph_subtype_val (U := OC)
  have hLs : ContMDiff J I ∞ L.subtype := by
    apply (ContMDiff.subtypeVal_comp_iff OC _).mp
    change ContMDiff J I ∞ (C.subtype.comp L.subtype)
    rw [hF]
    exact hK.comp hf
  have hK₀loc : IsLocalDiffeomorph J J ∞ (K₀.subtype : K₀ → K) :=
    TauCeti.isLocalDiffeomorph_subtype_val (U := (⟨(K₀ : Set K), isOpen_connectedComponent⟩ :
      TopologicalSpace.Opens K))
  let eD : L ≃ₘ⟮J, J⟯ K₀ := { e.symm.toEquiv with contMDiff_toFun := heI, contMDiff_invFun := heS }
  have hfL : IsLocalDiffeomorph J J ∞ f :=
    fun x ↦ IsLocalDiffeomorphAt.comp (hf := eD.isLocalDiffeomorph x) (hg := hK₀loc (e.symm x))
  have hfSurj : Function.Surjective (homLieDifferential (I := J) (J := J) f) :=
    (hfL.mfderivToContinuousLinearEquiv (by simp) 1).surjective
  have hCi : Function.Injective (homLieDifferential (I := I) (J := I) C.subtype) :=
    (hCL.mfderivToContinuousLinearEquiv (by simp) 1).injective
  have hdiff (Y : GroupLieAlgebra J L) :
      homLieDifferential (I := I) (J := I) C.subtype (homLieDifferential (I := J) (J := I) L.subtype Y) =
        homLieDifferential (I := J) (J := I) K.subtype (homLieDifferential (I := J) (J := J) f Y) := by
    have h := congrArg (fun g : L →* G ↦ homLieDifferential (I := J) (J := I) g Y) hF
    rw [homLieDifferential_comp L.subtype C.subtype hLs hCL.contMDiff,
      homLieDifferential_comp f K.subtype hf hK] at h
    exact h
  have hRange (X : GroupLieAlgebra I C) :
      X ∈ (homLieDifferential (I := J) (J := I) L.subtype).toLinearMap.range ↔
        homLieDifferential (I := I) (J := I) C.subtype X ∈
          (homLieDifferential (I := J) (J := I) K.subtype).toLinearMap.range := by
    constructor
    · rintro ⟨Y, rfl⟩
      exact ⟨_, (hdiff Y).symm⟩
    · rintro ⟨Y, hY⟩
      obtain ⟨Z, hZ⟩ := hfSurj Y
      exact ⟨Z, hCi ((hdiff Z).trans
        ((congrArg (homLieDifferential (I := J) (J := I) K.subtype) hZ).trans hY))⟩
  have ht (i : ι) (t : ℝ) : rot i t ∈ K₀ := by
    change rot i t ∈ connectedComponent (1 : K)
    have h : t ∈ connectedComponent (0 : ℝ) := by simp [PreconnectedSpace.connectedComponent_eq_univ]
    simpa only [h₀ i] using (hr i).continuous.mapsTo_connectedComponent (0 : ℝ) h
  let γ₀ (i : ι) (t : ℝ) : K₀ := ⟨rot i t, ht i t⟩
  let γ (i : ι) := e ∘ γ₀ i
  have hγ₀ (i : ι) : γ i 0 = 1 := by
    change e (γ₀ i 0) = 1
    rw [show γ₀ i 0 = 1 from Subtype.ext (h₀ i), map_one]
  have hγs (i : ι) : ContMDiff 𝓘(ℝ, ℝ) J ∞ (γ i) :=
    heS.comp ((ContMDiff.subtypeVal_comp_iff
      (⟨(K₀ : Set K), isOpen_connectedComponent⟩ : TopologicalSpace.Opens K) _).mp (hr i))
  have hγm (i : ι) (s t : ℝ) : γ i (s + t) = γ i s * γ i t := by
    change e (γ₀ i (s + t)) = _
    rw [show γ₀ i (s + t) = γ₀ i s * γ₀ i t from Subtype.ext (hm i s t), map_mul] <;> rfl
  refine ⟨j, fun _ ↦ rfl, c, hLie, inferInstance, inferInstance,
    hLs, hRange, γ, hγ₀, hγs, hγm, fun _ _ ↦ rfl, ?_⟩
  intro i
  have h₁ := rootCompactGenerator_comp_monoidHom L.subtype hLs (γ i) (hγs i) (hγ₀ i)
  have h₂ := rootCompactGenerator_comp_monoidHom C.subtype hCL.contMDiff
    (L.subtype ∘ γ i) (hLs.comp (hγs i)) (by simp only [Function.comp_apply, hγ₀ i, map_one])
  rw [h₁] at h₂
  rw [← h₂, rootCompactGenerator_eq_mfderiv] <;> rfl

end Langlands.RealCoveringGroups
