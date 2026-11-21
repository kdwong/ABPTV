import LanglandsLean.RepresentationTheory.RealCoveringGroups.DoubleCoverPullbackMonodromy
import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.Basic

/-! # Classification of pullback covers by simple rotations -/

noncomputable section

open RealCoveringGroup unitInterval

namespace Langlands.RealCoveringGroups

universe u v

open RootPairing

/-- A predicate that depends only on root length can be detected on
the simple roots of a prescribed base.

Blueprint: unitary_shimura.central_double_cover_definition
-/
theorem exists_simpleRoot_of_length_invariant
    {A M N : Type*} [Finite A] [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N]
    (P : RootPairing A ℝ M N) [P.IsCrystallographic] [P.IsReduced]
    (B : P.RootPositiveForm ℤ) (Δ : P.Base) (p : A → Prop)
    (hp : ∀ i j, B.rootLength i = B.rootLength j → (p i ↔ p j)) :
    (∃ i, p i) ↔ ∃ j : Δ.support, p j := by
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨j, hj, he⟩ := B.exists_mem_support_rootLength_eq Δ i
    exact ⟨⟨j, hj⟩, (hp i j he).mp hi⟩
  · rintro ⟨j, hj⟩
    exact ⟨j.1, hj⟩

/-- The long-root monodromy formula for every root implies the same
formula and detection on any prescribed base.

Blueprint: unitary_shimura.central_double_cover_definition
-/
theorem simpleRotationMonodromy_of_allRootMonodromy
    {H F : Type*} [Group H] [Group F] [TopologicalSpace H] [TopologicalSpace F]
    {A M N : Type*} [Finite A] [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N]
    (P : RootPairing A ℝ M N) [P.IsCrystallographic] [P.IsReduced]
    (B : P.RootPositiveForm ℤ) (Δ : P.Base)
    (D : AlgebraicDoubleCover H F) (hD : IsCoveringMap (D.proj : F → H))
    (p : A → RealSL 2 →* H) (hp : ∀ i, Continuous (p i))
    (hex : ∃ i, P.IsG2 ∨ ∀ j, B.rootLength j ≤ B.rootLength i)
    (hmon : ∀ i, let γ := rankOneRotationLoop (p i) (hp i)
      hD.liftPath γ 1 (γ.source.trans D.proj.map_one.symm) 1 = 1 ↔
        ¬ (P.IsG2 ∨ ∀ j, B.rootLength j ≤ B.rootLength i)) :
    (∃ i : Δ.support, P.IsG2 ∨ ∀ j, B.rootLength j ≤ B.rootLength i) ∧
    ∀ i : Δ.support, let γ := rankOneRotationLoop (p i) (hp i)
      hD.liftPath γ 1 (γ.source.trans D.proj.map_one.symm) 1 = 1 ↔
        ¬ (P.IsG2 ∨ ∀ j, B.rootLength j ≤ B.rootLength i) := by
  have he (i j : A) (h : B.rootLength i = B.rootLength j) :
      (P.IsG2 ∨ ∀ k, B.rootLength k ≤ B.rootLength i) ↔
        (P.IsG2 ∨ ∀ k, B.rootLength k ≤ B.rootLength j) := by rw [h]
  exact ⟨(exists_simpleRoot_of_length_invariant P B Δ _ he).mp hex, fun i ↦ hmon i⟩

variable {H G V : Type*} [Group H] [Group G] [Group V]
  [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace V]
  [IsTopologicalGroup H] [IsTopologicalGroup G] [IsTopologicalGroup V]

/-- If the simple full rotations detect a nontrivial double cover of
the source, the pullback is path connected precisely when some original
full rotation corresponding to a simple root has nonclosed lift.

Blueprint: unitary_shimura.central_double_cover_definition
-/
theorem doubleCoverPullback_pathConnected_iff_of_simpleRotations
    [PathConnectedSpace H] (C : AlgebraicDoubleCover G V) (f : H →* G)
    (hC : IsTopologicalDoubleCover C) (hf : Continuous f)
    {A : Type*} (p : A → RealSL 2 →* H) (hp : ∀ i, Continuous (p i))
    (q : A → RealSL 2 →* G) (hq : ∀ i, Continuous (q i))
    (he : ∀ i, f.comp (p i) = q i)
    (hdetect : let B := doubleCoverPullback C f
      let hB := isTopologicalDoubleCover_doubleCoverPullback C f hC hf
      PathConnectedSpace (doubleCoverPullbackSubgroup C f) →
      ∃ i, let γ := rankOneRotationLoop (p i) (hp i)
        hB.liftPath γ 1 (γ.source.trans B.proj.map_one.symm) 1 ≠ 1) :
    PathConnectedSpace (doubleCoverPullbackSubgroup C f) ↔
      ∃ i, let η := rankOneRotationLoop (q i) (hq i)
        hC.liftPath η 1 (η.source.trans C.proj.map_one.symm) 1 ≠ 1 := by
  let B := doubleCoverPullback C f
  let hB := isTopologicalDoubleCover_doubleCoverPullback C f hC hf
  have hreturn i := doubleCoverPullback_rankOneRotation_returns_iff
    C f hC hf (p i) (hp i) (q i) (hq i) (he i)
  constructor
  · intro h
    obtain ⟨i, hi⟩ := hdetect h
    exact ⟨i, fun hi' ↦ hi ((hreturn i).mpr hi')⟩
  · rintro ⟨i, hi⟩
    let γ := rankOneRotationLoop (p i) (hp i)
    let Γ := hB.liftPath γ 1 (γ.source.trans B.proj.map_one.symm)
    have hproj : B.proj (Γ 1) = 1 :=
      (congrFun (hB.liftPath_lifts γ 1 _) 1).trans γ.target
    have hz : Γ 1 = B.z := ((B.kernel_iff _).mp hproj).resolve_left
      (fun h ↦ hi ((hreturn i).mp h))
    exact DoubleCoverDifference.pathConnectedSpace_of_joined_kernel B hB
      ⟨⟨Γ, hB.liftPath_zero γ 1 _, hz⟩⟩

/-- If every connected double cover of the source has the prescribed
monodromy on a family of loops, a connected pullback is equivalent
to the prescribed connected double cover over the source.

Blueprint: unitary_shimura.central_double_cover_definition
-/
theorem exists_doubleCoverPullback_equiv_of_simpleRotationMonodromy
    {H V W : Type u} {G : Type v} [Group H] [Group G] [Group V] [Group W]
    [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace V] [TopologicalSpace W]
    [IsTopologicalGroup H] [IsTopologicalGroup G] [IsTopologicalGroup V]
    [IsTopologicalGroup W] [T2Space H] [T2Space V] [T2Space W]
    [PathConnectedSpace H] [LocallyPathConnectedSpace H] [ConnectedSpace W]
    (C : AlgebraicDoubleCover G V) (D : AlgebraicDoubleCover H W)
    (f : H →* G) (hC : IsTopologicalDoubleCover C) (hf : Continuous f)
    (hD : IsTopologicalDoubleCover D)
    (hconn : PathConnectedSpace (doubleCoverPullbackSubgroup C f))
    {A : Type*} (γ : A → Path (1 : H) 1) (returns : A → Prop)
    (hmon : ∀ {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
      [T2Space F] [ConnectedSpace F]
      (D' : AlgebraicDoubleCover H F) (hD' : IsCoveringMap (D'.proj : F → H)),
      (∃ i, ¬ returns i) ∧ ∀ i,
        hD'.liftPath (γ i) 1 ((γ i).source.trans D'.proj.map_one.symm) 1 = 1 ↔ returns i) :
    ∃ e : doubleCoverPullbackSubgroup C f ≃ₜ* W,
      (∀ x, D.proj (e x) = (doubleCoverPullback C f).proj x) ∧
      e (doubleCoverPullback C f).z = D.z := by
  let B := doubleCoverPullback C f
  let hB := isTopologicalDoubleCover_doubleCoverPullback C f hC hf
  let _ := hconn
  obtain ⟨e, he⟩ := DoubleCoverDifference.exists_equiv_of_agrees_on_detecting_loops
    B D hB hD γ
    (fun i ↦ ((hmon B hB).2 i).trans ((hmon D hD).2 i).symm) (by
      dsimp only
      intro h
      let _ := h
      let Q := DoubleCoverDifference.cover B D
      let hQ := DoubleCoverDifference.isCoveringMap_cover B D hB hD
      obtain ⟨⟨i, hi⟩, hq⟩ := hmon Q hQ
      exact ⟨i, fun h ↦ hi ((hq i).mp h)⟩)
  refine ⟨e, he, ?_⟩
  have hp : D.proj (e B.z) = 1 := (he B.z).trans B.proj_z
  exact ((D.kernel_iff _).mp hp).resolve_left
    (fun h ↦ B.z_ne_one (e.injective (h.trans e.map_one.symm)))

/-- A pullback along a homomorphism intertwining the chosen rank-one
maps is either equivalent to the prescribed connected cover or splits
continuously, according to whether some original full rotation has
nonclosed lift.

Blueprint: unitary_shimura.central_double_cover_definition
-/
theorem doubleCoverPullback_classification_of_simpleRotationMonodromy
    {H V W : Type u} {G : Type v} [Group H] [Group G] [Group V] [Group W]
    [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace V] [TopologicalSpace W]
    [IsTopologicalGroup H] [IsTopologicalGroup G] [IsTopologicalGroup V]
    [IsTopologicalGroup W] [T2Space H] [T2Space V] [T2Space W]
    [PathConnectedSpace H] [LocallyPathConnectedSpace H] [ConnectedSpace W]
    (C : AlgebraicDoubleCover G V) (D : AlgebraicDoubleCover H W)
    (f : H →* G) (hC : IsTopologicalDoubleCover C) (hf : Continuous f)
    (hD : IsTopologicalDoubleCover D)
    {A : Type*} (p : A → RealSL 2 →* H) (hp : ∀ i, Continuous (p i))
    (q : A → RealSL 2 →* G) (hq : ∀ i, Continuous (q i))
    (he : ∀ i, f.comp (p i) = q i)
    (returns : A → Prop)
    (hmon : ∀ {F : Type u} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
      [T2Space F] [ConnectedSpace F]
      (D' : AlgebraicDoubleCover H F) (hD' : IsCoveringMap (D'.proj : F → H)),
      (∃ i, ¬ returns i) ∧ ∀ i,
        let γ := rankOneRotationLoop (p i) (hp i)
        hD'.liftPath γ 1 (γ.source.trans D'.proj.map_one.symm) 1 = 1 ↔ returns i) :
    let B := doubleCoverPullback C f
    let nontrivial := ∃ i, let η := rankOneRotationLoop (q i) (hq i)
      hC.liftPath η 1 (η.source.trans C.proj.map_one.symm) 1 ≠ 1
    (nontrivial ↔ PathConnectedSpace (doubleCoverPullbackSubgroup C f)) ∧
    (nontrivial → ∃ e : doubleCoverPullbackSubgroup C f ≃ₜ* W,
      (∀ x, D.proj (e x) = B.proj x) ∧ e B.z = D.z) ∧
    (¬ nontrivial → ∃ s : H →* doubleCoverPullbackSubgroup C f, Continuous s ∧
      B.proj.comp s = MonoidHom.id H) := by
  intro B nontrivial
  have hc := doubleCoverPullback_pathConnected_iff_of_simpleRotations C f hC hf p hp q hq he
    (fun h ↦ by
      let _ := h
      obtain ⟨⟨i, hi⟩, hreturn⟩ := hmon B (isTopologicalDoubleCover_doubleCoverPullback C f hC hf)
      exact ⟨i, fun h ↦ hi ((hreturn i).mp h)⟩)
  refine ⟨hc.symm, fun h ↦ ?_, fun h ↦ ?_⟩
  · exact exists_doubleCoverPullback_equiv_of_simpleRotationMonodromy C D f hC hf hD
      (hc.mpr h) (fun i ↦ rankOneRotationLoop (p i) (hp i)) returns hmon
  · exact exists_doubleCoverPullback_section_of_not_pathConnected C f hC hf (fun h' ↦ h (hc.mp h'))

end Langlands.RealCoveringGroups
