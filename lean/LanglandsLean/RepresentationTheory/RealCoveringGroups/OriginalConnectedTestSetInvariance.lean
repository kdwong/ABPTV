import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalReductiveTestSetGeometry

/-!
# Original connected compact normalizer invariance of the literal test set

Home node: unitary_shimura.original_reductive_test_set_geometry.
Connectedness preserves each original simple ideal individually.
Draft: verification is deferred until all remaining proofs are written.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open LieAlgebra LieModule Langlands.RootData
open scoped ContDiff Manifold TensorProduct Classical

namespace Langlands.RealCoveringGroups

local instance originalConnectedTestSetRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {EG HG G EK HK K A : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G] [T2Space G]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK} [IK.Boundaryless]
  [Group K] [TopologicalSpace K] [ChartedSpace HK K] [LieGroup IK ∞ K]
  [T2Space K] [CompactSpace K] [ConnectedSpace K]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A]

local notation "L" => GroupLieAlgebra IG G

local instance originalConnectedTestSetTargetFinite : FiniteDimensional ℝ L := by
  change FiniteDimensional ℝ EG
  infer_instance

set_option maxHeartbeats 1500000 in
/-- An original connected compact Cartan normalizer preserves the literal
componentwise reductive tested coroot set, with every original ideal retained.

Blueprint: unitary_shimura.original_reductive_test_set_geometry
-/
theorem lieAdjoint_mem_reductiveLevelCorootSet_of_normalizes
    [HasCentralRadical ℝ L]
    (p : K →* G) (hp : ContMDiff IK IG ∞ p)
    (ρ : G →* Aˣ) (hρ : ContMDiff IG 𝓘(ℝ, A) ∞ ρ) (hρi : Function.Injective ρ)
    (θ : MulAut G) (hs : ContMDiff IG IG ∞ θ) (hi : ContMDiff IG IG ∞ θ.symm)
    (hpf : ∀ k, θ (p k) = p k)
    (hθ : IsCartanInvolution (derivedLieEquiv (mulAutDifferential θ hs hi)))
    (b : LieSubalgebra ℝ L) [b.IsCartanSubalgebra]
    (k : K)
    (hb : b.map (LieGroups.lieAdjointEquiv (I := IG) (p k)).toLieHom = b)
    (T : ℂ ⊗[ℝ] L)
    (hT : T ∈ reductiveLevelCorootSet (mulAutDifferential θ hs hi) hθ b) :
    complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := IG) (p k)) T ∈
      reductiveLevelCorootSet (mulAutDifferential θ hs hi) hθ b := by
  classical
  let θL := mulAutDifferential θ hs hi
  let D := derivedSeries ℝ L 1
  let : IsKilling ℝ D := isKilling_derivedSeries
  let : LieAlgebra.IsSemisimple ℝ D := inferInstance
  obtain ⟨I, Δ, U, hU, hUT⟩ := exists_component_levelCorootSet_of_mem θL hθ b T hT
  let : IsKilling ℝ I.1 := isKilling_ideal I.1
  let θD := derivedLieEquiv θL
  let θI := (exists_cartanInvolution_ideal θD hθ I.1).choose
  have hθI := (exists_cartanInvolution_ideal θD hθ I.1).choose_spec.1
  let bD := b.comap D.incl
  let : bD.IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries b
  let bI := bD.comap I.1.incl
  let : bI.IsCartanSubalgebra := isCartanSubalgebra_comap_of_complementary_ideal bD I.1 I.1ᶜ
    (LieSubmodule.isCompl_toSubmodule.mpr (isCompl_compl (x := I.1)))
  let bIC := complexifiedLieSubalgebra bI
  let : bIC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra bI
  let : IsKilling ℂ (ℂ ⊗[ℝ] I.1) := isKilling_complexification
  obtain ⟨Q, e, _, heIncl, _⟩ := exists_ambient_ideal_of_derived_ideal I.1
  obtain ⟨dQ, hdQ⟩ := exists_ideal_adjoint_equiv_of_connected p hp ρ hρ hρi Q k
  let dI := (e.trans dQ).trans e.symm
  let j := D.incl.comp I.1.incl
  have heSymm (X : Q) : j (e.symm X) = (X : L) := by
    have h := heIncl (e.symm X)
    rw [e.apply_symm_apply] at h
    exact h.symm
  have hdI (X : I.1) : j (dI X) = LieGroups.lieAdjoint (I := IG) (p k) (j X) := by
    change j (e.symm (dQ (e X))) = _
    rw [heSymm, hdQ, heIncl]
    rfl
  have hθj (X : I.1) : j (θI X) = θL (j X) := congrArg Subtype.val (hθI X)
  have hjinj : Function.Injective j := by
    intro X Y h
    exact Subtype.ext (Subtype.ext h)
  have hcomm (X : I.1) : θI (dI X) = dI (θI X) := by
    apply hjinj
    rw [hθj, hdI, hdI, hθj]
    have h := LieGroups.homLieDifferential_adjoint θ.toMonoidHom hs (p k) (j X)
    change θL (LieGroups.lieAdjoint (I := IG) (p k) (j X)) =
      LieGroups.lieAdjoint (I := IG) (θ (p k)) (θL (j X)) at h
    rwa [hpf k] at h
  have hmaple : bI.map dI.toLieHom ≤ bI := by
    rintro _ ⟨X, hX, rfl⟩
    change j (dI X) ∈ b
    rw [hdI]
    exact hb ▸ (show LieGroups.lieAdjoint (I := IG) (p k) (j X) ∈
      b.map (LieGroups.lieAdjointEquiv (I := IG) (p k)).toLieHom from ⟨j X, hX, rfl⟩)
  have hmap : bI.map dI.toLieHom = bI := by
    apply LieSubalgebra.toSubmodule_injective
    exact Submodule.eq_of_le_of_finrank_le hmaple
      (LinearEquiv.finrank_map_eq dI.toLinearEquiv bI.toSubmodule).ge
  let dIC := complexificationLieEquiv dI
  have hmapC : bIC.map dIC.toLieHom = bIC := by
    rw [← complexifiedLieSubalgebra_map_lieEquiv bI dI, hmap]
  have hset := image_levelCorootSet_eq_of_normalizes bIC (complexificationLieEquiv θI)
    dIC (complexificationLieEquiv_commutes θI dI hcomm) hmapC Δ
  have hmem : dIC U ∈ levelCorootSet bIC (complexificationLieEquiv θI) Δ :=
    hset ▸ Set.mem_image_of_mem dIC hU
  have hnat (V : ℂ ⊗[ℝ] I.1) :
      D.incl.toLinearMap.baseChange ℂ (I.1.incl.toLinearMap.baseChange ℂ (dIC V)) =
        complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := IG) (p k))
          (D.incl.toLinearMap.baseChange ℂ (I.1.incl.toLinearMap.baseChange ℂ V)) := by
    induction V using TensorProduct.induction_on with
    | zero => simp
    | tmul c X =>
      simp only [dIC, complexificationLieEquiv_tmul, LinearMap.baseChange_tmul]
      exact congrArg (fun Y : L ↦ c ⊗ₜ[ℝ] Y) (hdI X)
    | add V W hV hW => simp only [map_add, hV, hW]
  have hm := mem_reductiveLevelCorootSet_of_component_mem θL hθ b I.1 I.2 θI hθI Δ
    (dIC U) hmem
  rwa [hnat, hUT] at hm

end Langlands.RealCoveringGroups

