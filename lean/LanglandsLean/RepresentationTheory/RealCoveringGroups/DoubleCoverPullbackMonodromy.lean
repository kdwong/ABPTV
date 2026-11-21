import LanglandsLean.RepresentationTheory.RealCoveringGroups.DoubleCoverPullback
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DoubleCoverDifference
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoverRotationMonodromy
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Connected.PathComponentOne

noncomputable section

open RealCoveringGroup unitInterval

namespace Langlands.RealCoveringGroups

variable {H G V : Type*} [Group H] [Group G] [Group V]
  [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace V]
  [IsTopologicalGroup H] [IsTopologicalGroup G] [IsTopologicalGroup V]

/-- A loop lifts to a closed loop in the pullback double cover if and
only if its image lifts to a closed loop in the original double cover.

Blueprint: unitary_shimura.central_double_cover_definition
-/
theorem doubleCoverPullback_liftPath_returns_iff
    (C : AlgebraicDoubleCover G V) (f : H →* G)
    (hC : IsTopologicalDoubleCover C) (hf : Continuous f) (γ : Path (1 : H) 1) :
    let B := doubleCoverPullback C f
    let hB := isTopologicalDoubleCover_doubleCoverPullback C f hC hf
    let γG := (γ.map hf).cast f.map_one.symm f.map_one.symm
    hB.liftPath γ 1 (γ.source.trans B.proj.map_one.symm) 1 = 1 ↔
      hC.liftPath γG 1 (γG.source.trans C.proj.map_one.symm) 1 = 1 := by
  intro B hB γG
  let P := doubleCoverPullbackSubgroup C f
  let F := doubleCoverPullbackToTotal C f
  have hF : Continuous F := continuous_snd.comp continuous_subtype_val
  let Γ := hB.liftPath γ 1 (γ.source.trans B.proj.map_one.symm)
  have hΓ : C.proj ∘ (F ∘ Γ) = γG := by
    funext t
    change C.proj (F (Γ t)) = f (γ t)
    rw [show C.proj (F (Γ t)) = f (B.proj (Γ t)) from
      DFunLike.congr_fun (doubleCoverPullback_commutes C f) (Γ t)]
    exact congrArg f (congrFun (hB.liftPath_lifts γ 1 _) t)
  have hΓ₀ : (F ∘ Γ) 0 = 1 := by
    change F (Γ 0) = 1
    rw [hB.liftPath_zero γ 1 _, map_one]
  have heq : F ∘ Γ = hC.liftPath γG 1 (γG.source.trans C.proj.map_one.symm) :=
    (hC.eq_liftPath_iff (γG.source.trans C.proj.map_one.symm)).mpr
      ⟨hF.comp Γ.continuous, hΓ, hΓ₀⟩
  rw [← congrFun heq 1]
  change Γ 1 = 1 ↔ (Γ 1 : P).val.2 = 1
  refine ⟨fun h ↦ congrArg (fun x : P ↦ x.val.2) h, fun h ↦ ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · exact (congrFun (hB.liftPath_lifts γ 1 _) 1).trans γ.target
  · exact h

omit [TopologicalSpace H] [IsTopologicalGroup H] in
/-- A continuous group homomorphism over the factor map carries the
lift of the prescribed rotation to the ambient lift. This also identifies
their values at the half-turn.

Blueprint: unitary_shimura.central_double_cover_definition
-/
theorem map_rankOneRotationLift_eq_of_coverHom
    {W : Type*} [Group W] [TopologicalSpace W]
    (C : AlgebraicDoubleCover G V) (D : AlgebraicDoubleCover H W)
    (hC : IsTopologicalDoubleCover C) (f : H →* G)
    (F : W →* V) (hF : Continuous F) (hproj : C.proj.comp F = f.comp D.proj)
    (p : RealSL 2 →* H) (q : RealSL 2 →* G) (h : f.comp p = q)
    (r : ℝ → W) (s : ℝ → V) (hr : Continuous r) (hs : Continuous s)
    (hr₀ : r 0 = 1) (hs₀ : s 0 = 1)
    (hrp : ∀ t, D.proj (r t) = p (sl2Rotation t))
    (hsp : ∀ t, C.proj (s t) = q (sl2Rotation t)) :
    ∀ t, F (r t) = s t := by
  have hbase : C.proj ∘ (F ∘ r) = C.proj ∘ s := by
    funext t
    change C.proj (F (r t)) = C.proj (s t)
    rw [show C.proj (F (r t)) = f (D.proj (r t)) from DFunLike.congr_fun hproj (r t),
      hrp, hsp]
    exact DFunLike.congr_fun h (sl2Rotation t)
  exact congrFun (hC.eq_of_comp_eq (hF.comp hr) hs hbase 0 (by simp [hr₀, hs₀]))

/-- The pulled-back cover of a path connected group is path connected
exactly when some loop has a nonclosed lift after projection to the
original base group.

Blueprint: unitary_shimura.central_double_cover_definition
-/
theorem doubleCoverPullback_pathConnected_iff
    [PathConnectedSpace H] (C : AlgebraicDoubleCover G V) (f : H →* G)
    (hC : IsTopologicalDoubleCover C) (hf : Continuous f) :
    PathConnectedSpace (doubleCoverPullbackSubgroup C f) ↔
      ∃ γ : Path (1 : H) 1,
        let γG := (γ.map hf).cast f.map_one.symm f.map_one.symm
        hC.liftPath γG 1 (γG.source.trans C.proj.map_one.symm) 1 ≠ 1 := by
  let B := doubleCoverPullback C f
  let hB := isTopologicalDoubleCover_doubleCoverPullback C f hC hf
  constructor
  · intro h
    let _ := h
    let Γ := PathConnectedSpace.somePath (1 : doubleCoverPullbackSubgroup C f) B.z
    let γ := (Γ.map hB.continuous).cast B.proj.map_one.symm B.proj_z.symm
    refine ⟨γ, fun hclosed ↦ B.z_ne_one ?_⟩
    have hΓ : (Γ : unitInterval → doubleCoverPullbackSubgroup C f) =
        hB.liftPath γ 1 (γ.source.trans B.proj.map_one.symm) :=
      (hB.eq_liftPath_iff (γ.source.trans B.proj.map_one.symm)).mpr
        ⟨Γ.continuous, rfl, Γ.source⟩
    exact Γ.target.symm.trans ((congrFun hΓ 1).trans
      ((doubleCoverPullback_liftPath_returns_iff C f hC hf γ).mpr hclosed))
  · rintro ⟨γ, hnonclosed⟩
    let Γ := hB.liftPath γ 1 (γ.source.trans B.proj.map_one.symm)
    have hproj : B.proj (Γ 1) = 1 :=
      (congrFun (hB.liftPath_lifts γ 1 _) 1).trans γ.target
    have hne : Γ 1 ≠ 1 := fun hclosed ↦
      hnonclosed ((doubleCoverPullback_liftPath_returns_iff C f hC hf γ).mp hclosed)
    have hz : Γ 1 = B.z := ((B.kernel_iff _).mp hproj).resolve_left hne
    exact DoubleCoverDifference.pathConnectedSpace_of_joined_kernel B hB
      ⟨⟨Γ, hB.liftPath_zero γ 1 _, hz⟩⟩

/-- Intertwined rank-one homomorphisms have the same full-rotation
monodromy in the pulled-back and original double covers.

Blueprint: unitary_shimura.central_double_cover_definition
-/
theorem doubleCoverPullback_rankOneRotation_returns_iff
    (C : AlgebraicDoubleCover G V) (f : H →* G)
    (hC : IsTopologicalDoubleCover C) (hf : Continuous f)
    (p : RealSL 2 →* H) (hp : Continuous p)
    (q : RealSL 2 →* G) (hq : Continuous q) (h : f.comp p = q) :
    let B := doubleCoverPullback C f
    let hB := isTopologicalDoubleCover_doubleCoverPullback C f hC hf
    let γ := rankOneRotationLoop p hp
    let η := rankOneRotationLoop q hq
    hB.liftPath γ 1 (γ.source.trans B.proj.map_one.symm) 1 = 1 ↔
      hC.liftPath η 1 (η.source.trans C.proj.map_one.symm) 1 = 1 := by
  intro B hB γ η
  have heq : (γ.map hf).cast f.map_one.symm f.map_one.symm = η := by
    ext t
    exact DFunLike.congr_fun h (sl2Rotation (Path.segment (0 : ℝ) (2 * Real.pi) t))
  simpa only [heq] using doubleCoverPullback_liftPath_returns_iff C f hC hf γ

/-- If the pullback double cover of a path connected, locally path
connected group is disconnected, its projection has a continuous
homomorphic section.

Blueprint: unitary_shimura.central_double_cover_definition
-/
theorem exists_doubleCoverPullback_section_of_not_pathConnected
    [PathConnectedSpace H] [LocallyPathConnectedSpace H]
    (C : AlgebraicDoubleCover G V) (f : H →* G)
    (hC : IsTopologicalDoubleCover C) (hf : Continuous f)
    (hn : ¬ PathConnectedSpace (doubleCoverPullbackSubgroup C f)) :
    ∃ s : H →* doubleCoverPullbackSubgroup C f, Continuous s ∧
      (doubleCoverPullback C f).proj.comp s = MonoidHom.id H := by
  let P := doubleCoverPullbackSubgroup C f
  let B := doubleCoverPullback C f
  let hB := isTopologicalDoubleCover_doubleCoverPullback C f hC hf
  let : LocallyPathConnectedSpace P := DoubleCoverDifference.locallyPathConnectedSpace_of_cover hB
  let U := Subgroup.pathComponentOne P
  have hz : B.z ∉ U := fun h ↦ hn (DoubleCoverDifference.pathConnectedSpace_of_joined_kernel B hB h)
  let π := B.proj.comp U.subtype
  have hπi : Function.Injective π := by
    intro x y hxy
    have hker : B.proj ((x : P) * (y : P)⁻¹) = 1 := by
      change B.proj (x : P) = B.proj (y : P) at hxy
      rw [map_mul, map_inv, hxy, mul_inv_cancel]
    have hmem : (x : P) * (y : P)⁻¹ ∈ U := U.mul_mem x.2 (U.inv_mem y.2)
    rcases (B.kernel_iff _).mp hker with he | he
    · exact Subtype.ext (mul_inv_eq_one.mp he)
    · exact False.elim (hz (he ▸ hmem))
  have hπs : Function.Surjective π := by
    intro x
    let γ : Path (1 : H) x := PathConnectedSpace.somePath _ _
    let Γ := hB.liftPath γ 1 (γ.source.trans B.proj.map_one.symm)
    refine ⟨⟨Γ 1, ⟨⟨Γ, hB.liftPath_zero γ 1 _, rfl⟩⟩⟩, ?_⟩
    exact (congrFun (hB.liftPath_lifts γ 1 _) 1).trans γ.target
  let e := MulEquiv.ofBijective π ⟨hπi, hπs⟩
  have hπc : Continuous π := hB.continuous.comp continuous_subtype_val
  have hπo : IsOpenMap π := hB.isOpenMap.domRestrict (IsOpen.pathComponent 1)
  let e₀ := e.toEquiv.toHomeomorphOfContinuousOpen hπc hπo
  let s := U.subtype.comp e.symm.toMonoidHom
  refine ⟨s, continuous_subtype_val.comp e₀.symm.continuous, ?_⟩
  apply MonoidHom.ext
  exact e.apply_symm_apply

end Langlands.RealCoveringGroups
