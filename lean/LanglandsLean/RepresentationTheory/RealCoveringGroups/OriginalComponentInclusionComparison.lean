import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalDerivedIdealInclusions
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalIdealLevelCorootComparison
import Mathlib.Algebra.Lie.Weights.IsSimple

/-!
# Component comparison through the original derived inclusion

Home node: unitary_shimura.original_component_inclusion_comparison.
The original group and every original inclusion are retained.
Draft: verification is deferred until all remaining proofs are written.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open LieAlgebra LieModule Langlands.RootData
open scoped ContDiff Manifold TensorProduct Classical

namespace Langlands.RealCoveringGroups

local instance originalComponentInclusionRegularity :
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

local instance originalComponentInclusionTargetFinite : FiniteDimensional ℝ L := by
  change FiniteDimensional ℝ EG
  infer_instance

private theorem complexified_inclusion_adjoint
    (p : K →* G) (Q : LieIdeal ℝ L) (k : K) (d : Q ≃ₗ⁅ℝ⁆ Q)
    (hd : ∀ X : Q, (d X : L) = LieGroups.lieAdjoint (I := IG) (p k) (X : L))
    (T : ℂ ⊗[ℝ] Q) :
    Q.incl.toLinearMap.baseChange ℂ (complexificationLieEquiv d T) =
      complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := IG) (p k))
        (Q.incl.toLinearMap.baseChange ℂ T) := by
  induction T using TensorProduct.induction_on with
  | zero => simp
  | tmul c X =>
      simp only [complexificationLieEquiv_tmul, LinearMap.baseChange_tmul]
      change c ⊗ₜ[ℝ] (d X : L) = c ⊗ₜ[ℝ] LieGroups.lieAdjoint (I := IG) (p k) (X : L)
      exact congrArg (fun Y : L ↦ c ⊗ₜ[ℝ] Y) (hd X)
  | add T U hT hU => simp only [map_add, hT, hU]

set_option maxHeartbeats 3000000 in
/-- The original intrinsic component coroot set compares in both directions
through the unchanged original derived and ambient inclusions.

Blueprint: unitary_shimura.original_component_inclusion_comparison
-/
theorem original_component_inclusion_levelCorootSet_comparisons
    [HasCentralRadical ℝ L]
    (p : K →* G) (hp : ContMDiff IK IG ∞ p)
    (ρ : G →* Aˣ) (hρ : ContMDiff IG 𝓘(ℝ, A) ∞ ρ) (hρi : Function.Injective ρ)
    (θ : MulAut G) (hs : ContMDiff IG IG ∞ θ) (hi : ContMDiff IG IG ∞ θ.symm)
    (hpf : ∀ k, θ (p k) = p k)
    (hrange : LinearMap.range (LieGroups.homLieHom p hp).toLinearMap =
      (fixedLieSubalgebra (mulAutDifferential θ hs hi)).toSubmodule)
    (hZ : ∀ Z ∈ center ℝ L, mulAutDifferential θ hs hi Z = -Z)
    (hθ : IsCartanInvolution (derivedLieEquiv (mulAutDifferential θ hs hi)))
    (I : LieIdeal ℝ (derivedSeries ℝ L 1))
    [IsKilling ℝ I] [LieAlgebra.IsSimple ℝ I]
    (θI : I ≃ₗ⁅ℝ⁆ I) (hCartanI : IsCartanInvolution θI)
    (hθI : ∀ X : I, ((θI X : derivedSeries ℝ L 1) : L) =
      mulAutDifferential θ hs hi ((X : derivedSeries ℝ L 1) : L))
    (a : LieSubalgebra ℝ I) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a I]
    [Nonempty a.root]
    (ha : ∀ H : a, θI (H : I) = -(H : I))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ I)
    (hφ : ∀ α, φ α ≠ 0)
    (he : ∀ α, φ α sl2E ∈ weightSpace I (α.1 : a → ℝ))
    (hτ : ∀ α X, φ α (sl2NegativeTranspose X) = θI (φ α X))
    (b : LieSubalgebra ℝ I) [b.IsCartanSubalgebra]
    (hbStable : ∀ X ∈ b, θI X ∈ b)
    (hcent : ∀ X : fixedLieSubalgebra θI,
      (∀ Y ∈ b ⊓ fixedLieSubalgebra θI, ⁅(X : I), Y⁆ = 0) ↔ (X : I) ∈ b) :
    let bC := complexifiedLieSubalgebra b
    let : bC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra b
    let : IsKilling ℂ (ℂ ⊗[ℝ] I) := isKilling_complexification
    let j := (derivedSeries ℝ L 1).incl.comp I.incl
    let jC := j.toLinearMap.baseChange ℂ
    ∀ Δ : (IsKilling.rootSystem bC).Base,
      (∀ α : a.root, ∃ T ∈ levelCorootSet bC (complexificationLieEquiv θI) Δ, ∃ k : K,
        jC T = complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := IG) (p k))
            (Complex.I ⊗ₜ[ℝ] j (normalizedRootGenerator (φ α))) ∨
          jC T = -complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := IG) (p k))
            (Complex.I ⊗ₜ[ℝ] j (normalizedRootGenerator (φ α)))) ∧
      ∀ T ∈ levelCorootSet bC (complexificationLieEquiv θI) Δ,
        ∃ (α : a.root) (k : K),
          jC T = complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := IG) (p k))
              (Complex.I ⊗ₜ[ℝ] j (normalizedRootGenerator (φ α))) ∨
            jC T = -complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := IG) (p k))
              (Complex.I ⊗ₜ[ℝ] j (normalizedRootGenerator (φ α))) := by
  classical
  intro bC _ _ j jC Δ
  obtain ⟨Q, e, hQ, heIncl, heInclC⟩ := exists_ambient_ideal_of_derived_ideal I
  let : IsKilling ℝ Q := LieAlgebra.isKilling_of_equiv e
  let : LieAlgebra.IsSimple ℝ Q :=
    { eq_bot_or_eq_top := by
        intro J
        rcases LieAlgebra.IsSimple.eq_bot_or_eq_top (LieIdeal.comap e.toLieHom J) with hJ | hJ
        · left
          apply bot_unique
          intro X hX
          have hx : e.symm X ∈ LieIdeal.comap e.toLieHom J := by
            change e (e.symm X) ∈ J
            simpa only [e.apply_symm_apply] using hX
          rw [hJ] at hx
          have hxzero : e.symm X = 0 := hx
          have hXzero : X = 0 :=
            e.symm.injective (hxzero.trans (map_zero e.symm).symm)
          simpa only [hXzero] using (⊥ : LieIdeal ℝ Q).zero_mem
        · right
          apply top_unique
          intro X _
          have hx : e.symm X ∈ LieIdeal.comap e.toLieHom J := by
            rw [hJ]
            trivial
          change e (e.symm X) ∈ J at hx
          simpa only [e.apply_symm_apply] using hx
      non_abelian := by
        intro habel
        exact LieAlgebra.IsSimple.non_abelian ℝ
          ((lie_abelian_iff_equiv_lie_abelian e).mpr habel) }
  let : LieAlgebra.IsSemisimple ℝ Q := inferInstance
  let θQ := (e.symm.trans θI).trans e
  have hconj (X : I) : θQ (e X) = e (θI X) := by
    simp only [θQ, LieEquiv.trans_apply, e.symm_apply_apply]
  have hCartanQ : IsCartanInvolution θQ := by
    constructor
    · intro X
      obtain ⟨Y, rfl⟩ := e.surjective X
      change θQ (θQ (e Y)) = e Y
      rw [hconj, hconj, hCartanI.1]
    · intro X hX
      obtain ⟨Y, rfl⟩ := e.surjective X
      have hY : Y ≠ 0 := fun h ↦ hX (by rw [h, map_zero])
      have h := hCartanI.2 Y hY
      change 0 < -killingForm ℝ Q (e Y) (θQ (e Y))
      rw [hconj, LieAlgebra.killingForm_of_equiv_apply e]
      exact h
  have hθQ (X : Q) : (θQ X : L) = mulAutDifferential θ hs hi (X : L) := by
    obtain ⟨Y, rfl⟩ := e.surjective X
    change (θQ (e Y) : L) = mulAutDifferential θ hs hi (e Y : L)
    rw [hconj, heIncl, hθI, ← heIncl]
  let aQ := a.map e.toLieHom
  let : aQ.IsCartanSubalgebra := isCartanSubalgebra_map_of_lieEquiv a e
  let : IsTriangularizable ℝ aQ Q := isTriangularizable_map_of_lieEquiv a e
  obtain ⟨E, _, hspaceE, _⟩ := exists_rootPairingEquiv_of_lieEquiv a aQ e rfl
  let : Nonempty aQ.root := Nonempty.map E.indexEquiv inferInstance
  let : (IsKilling.rootSystem aQ).IsIrreducible := inferInstance
  have haQ (H : aQ) : θQ (H : Q) = -(H : Q) := by
    obtain ⟨X, hX, hXH⟩ := H.property
    have hXH' : e X = (H : Q) := hXH
    rw [← hXH', hconj, ha ⟨X, hX⟩, map_neg]
  let φQ (α : aQ.root) := e.toLieHom.comp (φ (E.indexEquiv.symm α))
  have hφQ (α : aQ.root) : φQ α ≠ 0 := by
    intro hz
    apply hφ (E.indexEquiv.symm α)
    apply DFunLike.ext
    intro X
    apply e.injective
    change e (φ (E.indexEquiv.symm α) X) = e 0
    simpa only [φQ, LieHom.comp_apply, LieHom.zero_apply, LieEquiv.coe_coe, map_zero] using
      congrArg (fun f : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Q ↦ f X) hz
  have heQ (α : aQ.root) : φQ α sl2E ∈ weightSpace Q (α.1 : aQ → ℝ) := by
    have hE := weightSpace_le_genWeightSpace I _ (he (E.indexEquiv.symm α))
    have hEQ := (hspaceE (E.indexEquiv.symm α) _).mpr hE
    have hroot : e (φ (E.indexEquiv.symm α) sl2E) ∈ rootSpace aQ (α.1 : aQ → ℝ) := by
      simpa only [E.indexEquiv.apply_symm_apply] using hEQ
    apply (mem_weightSpace _ _).mpr
    intro H
    change ⁅(H : Q), e (φ (E.indexEquiv.symm α) sl2E)⁆ =
      α.1 H • e (φ (E.indexEquiv.symm α) sl2E)
    exact IsKilling.lie_eq_smul_of_mem_rootSpace hroot H
  have hτQ (α : aQ.root) (X : SpecialLinear.sl (Fin 2) ℝ) :
      φQ α (sl2NegativeTranspose X) = θQ (φQ α X) := by
    change e (φ (E.indexEquiv.symm α) (sl2NegativeTranspose X)) =
      θQ (e (φ (E.indexEquiv.symm α) X))
    rw [hτ, hconj]
  let bQ := b.map e.toLieHom
  let : bQ.IsCartanSubalgebra := isCartanSubalgebra_map_of_lieEquiv b e
  have hbStableQ (X : Q) (hX : X ∈ bQ) : θQ X ∈ bQ := by
    obtain ⟨Y, hY, rfl⟩ := hX
    exact ⟨θI Y, hbStable Y hY, (hconj Y).symm⟩
  have hcentQ (X : fixedLieSubalgebra θQ) :
      (∀ Y ∈ bQ ⊓ fixedLieSubalgebra θQ, ⁅(X : Q), Y⁆ = 0) ↔ (X : Q) ∈ bQ := by
    let XI : I := e.symm X
    have hXI : θI XI = XI := by
      apply e.injective
      change e (θI (e.symm (X : Q))) = e (e.symm (X : Q))
      rw [← hconj, e.apply_symm_apply,
        (mem_fixedLieSubalgebra θQ (X : Q)).mp X.property]
    let XIF : fixedLieSubalgebra θI := ⟨XI, (mem_fixedLieSubalgebra θI XI).mpr hXI⟩
    constructor
    · intro hc
      have hm : XI ∈ b := (hcent XIF).mp (by
        intro Y hY
        apply e.injective
        change e ⁅e.symm (X : Q), Y⁆ = e 0
        rw [map_zero, e.map_lie, e.apply_symm_apply]
        exact hc (e Y) ⟨⟨Y, hY.1, rfl⟩, (mem_fixedLieSubalgebra θQ _).mpr
          (by rw [hconj, (mem_fixedLieSubalgebra θI Y).mp hY.2])⟩)
      exact ⟨XI, hm, e.apply_symm_apply X⟩
    · intro hX Y hY
      obtain ⟨Z, hZ, hZX⟩ := hX
      obtain ⟨W, hW, hWY⟩ := hY.1
      have hbr : ⁅Z, W⁆ = 0 := congrArg Subtype.val
        (trivial_lie_zero b b (⟨Z, hZ⟩ : b) (⟨W, hW⟩ : b))
      rw [← hZX, ← hWY]
      change ⁅e Z, e W⁆ = 0
      rw [← e.map_lie, hbr, map_zero]
  let bQC := complexifiedLieSubalgebra bQ
  let : bQC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra bQ
  let : IsKilling ℂ (ℂ ⊗[ℝ] Q) := isKilling_complexification
  let ΔQ := Classical.choice (RootPairing.nonempty_base (IsKilling.rootSystem bQC))
  let eC := complexificationLieEquiv e
  have heComm (T : ℂ ⊗[ℝ] I) :
      complexificationLieEquiv θQ (eC T) = eC (complexificationLieEquiv θI T) := by
    induction T using TensorProduct.induction_on with
    | zero => simp
    | tmul c X => simp only [eC, complexificationLieEquiv_tmul, hconj]
    | add T U hT hU => simp only [map_add, hT, hU]
  have hmapC : bC.map eC.toLieHom = bQC :=
    (complexifiedLieSubalgebra_map_lieEquiv b e).symm
  have hset := image_levelCorootSet_eq_of_lieEquiv bC bQC eC
    (complexificationLieEquiv θI) (complexificationLieEquiv θQ) heComm hmapC Δ ΔQ
  obtain ⟨hforward, hconverse⟩ := original_ideal_levelCorootSet_comparisons
    p hp ρ hρ hρi θ hs hi hpf hrange Q θQ hCartanQ hθQ aQ haQ φQ hφQ heQ hτQ
      bQ hZ hθ hbStableQ hcentQ ΔQ
  have heJ (T : ℂ ⊗[ℝ] I) :
      Q.incl.toLinearMap.baseChange ℂ (eC T) = jC T := by
    induction T using TensorProduct.induction_on with
    | zero => simp
    | tmul c X =>
      simp only [jC, eC, complexificationLieEquiv_tmul, LinearMap.baseChange_tmul]
      change c ⊗ₜ[ℝ] (e X : L) = c ⊗ₜ[ℝ] j X
      exact congrArg (fun Y : L ↦ c ⊗ₜ[ℝ] Y) (heIncl X)
    | add T U hT hU => simp only [map_add, hT, hU]
  have hZQ (α : aQ.root) :
      Q.incl.toLinearMap.baseChange ℂ
          (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φQ α)) =
        Complex.I ⊗ₜ[ℝ] j (normalizedRootGenerator (φ (E.indexEquiv.symm α))) := by
    rw [LinearMap.baseChange_tmul]
    change Complex.I ⊗ₜ[ℝ] (e (normalizedRootGenerator (φ (E.indexEquiv.symm α))) : L) = _
    rw [heIncl]
    rfl
  constructor
  · intro α
    obtain ⟨TQ, hTQ, k, d, hd, hcor⟩ := hforward (E.indexEquiv α)
    obtain ⟨T, hT, hTT⟩ := hset.symm ▸ hTQ
    refine ⟨T, hT, k, ?_⟩
    have hnat := complexified_inclusion_adjoint p Q k d hd
      (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φQ (E.indexEquiv α)))
    rcases hcor with hcor | hcor
    · apply Or.inl
      have h := congrArg (Q.incl.toLinearMap.baseChange ℂ) hcor
      rw [← hTT, heJ, hnat, hZQ, E.indexEquiv.symm_apply_apply] at h
      exact h
    · apply Or.inr
      have h := congrArg (Q.incl.toLinearMap.baseChange ℂ) hcor
      rw [← hTT, heJ, map_neg, hnat, hZQ, E.indexEquiv.symm_apply_apply] at h
      exact h
  · intro T hT
    have hTQ : eC T ∈ levelCorootSet bQC (complexificationLieEquiv θQ) ΔQ :=
      hset ▸ Set.mem_image_of_mem eC hT
    obtain ⟨αQ, k, d, hd, hcor⟩ := hconverse (eC T) hTQ
    refine ⟨E.indexEquiv.symm αQ, k, ?_⟩
    have hnat := complexified_inclusion_adjoint p Q k d hd
      (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φQ αQ))
    rcases hcor with hcor | hcor
    · exact Or.inl (by
        have h := congrArg (Q.incl.toLinearMap.baseChange ℂ) hcor
        rw [heJ, hnat, hZQ] at h
        exact h)
    · exact Or.inr (by
        have h := congrArg (Q.incl.toLinearMap.baseChange ℂ) hcor
        rw [heJ, map_neg, hnat, hZQ] at h
        exact h)

end Langlands.RealCoveringGroups

