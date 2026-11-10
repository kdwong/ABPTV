import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalIdealSplitConjugacy
import LanglandsLean.RepresentationTheory.RealCoveringGroups.HighestWeightTestedRootTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SimultaneousCayleyCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexSplitCartan

/-!
# Long generator-coroot comparisons in an original ideal

Home node: unitary_shimura.original_ideal_long_coroot_comparison.
All compact conjugating elements belong to the original connected compact
group. Every ideal automorphism is its actual ambient adjoint restriction.
Draft: verification is deferred until all remaining proofs are written.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open LieAlgebra LieModule
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

local instance originalIdealLongComparisonRegularity :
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

local instance originalIdealLongComparisonTargetFinite : FiniteDimensional ℝ L := by
  change FiniteDimensional ℝ EG
  infer_instance

variable (p : K →* G) (hp : ContMDiff IK IG ∞ p)
  (ρ : G →* Aˣ) (hρ : ContMDiff IG 𝓘(ℝ, A) ∞ ρ) (hρi : Function.Injective ρ)
  (θ : MulAut G) (hs : ContMDiff IG IG ∞ θ) (hi : ContMDiff IG IG ∞ θ.symm)
  (hpf : ∀ k, θ (p k) = p k)
  (hrange : LinearMap.range (LieGroups.homLieHom p hp).toLinearMap =
    (fixedLieSubalgebra (mulAutDifferential θ hs hi)).toSubmodule)
  (Q : LieIdeal ℝ (GroupLieAlgebra IG G))
  [IsKilling ℝ Q] [LieAlgebra.IsSemisimple ℝ Q]
  (θQ : Q ≃ₗ⁅ℝ⁆ Q) (hCartan : IsCartanInvolution θQ)
  (hθincl : ∀ X : Q, (θQ X : GroupLieAlgebra IG G) =
    mulAutDifferential θ hs hi (X : GroupLieAlgebra IG G))
  (a : LieSubalgebra ℝ Q) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a Q]
  (ha : ∀ H : a, θQ (H : Q) = -(H : Q))
  (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Q)
  (hφ : ∀ α, φ α ≠ 0)
  (he : ∀ α, φ α sl2E ∈ weightSpace Q (α.1 : a → ℝ))
  (hτ : ∀ α X, φ α (sl2NegativeTranspose X) = θQ (φ α X))
  (b : LieSubalgebra ℝ Q) [b.IsCartanSubalgebra]

include hpf hθincl in
private theorem commutes_of_original_ideal_adjoint
    (k : K) (d : Q ≃ₗ⁅ℝ⁆ Q)
    (hd : ∀ X : Q, (d X : L) = LieGroups.lieAdjoint (I := IG) (p k) (X : L))
    (X : Q) : θQ (d X) = d (θQ X) := by
  apply Subtype.ext
  rw [hθincl, hd, hd]
  change LieGroups.homLieDifferential (I := IG) (J := IG) θ.toMonoidHom
    (LieGroups.lieAdjoint (I := IG) (p k) (X : L)) = _
  rw [LieGroups.homLieDifferential_adjoint θ.toMonoidHom hs]
  change LieGroups.lieAdjoint (I := IG) (θ (p k))
      (mulAutDifferential θ hs hi (X : L)) =
    LieGroups.lieAdjoint (I := IG) (p k) (θQ X : L)
  rw [hpf k, ← hθincl]

set_option maxHeartbeats 800000 in
include hp hρ hρi hs hi hpf hrange hCartan hθincl ha hφ he hτ in
/-- Every original long split generator has a noncompact long imaginary
coroot representative at the prescribed fundamental Cartan of its original ideal.

Blueprint: unitary_shimura.original_ideal_long_coroot_comparison
-/
theorem exists_compact_ideal_conjugates_long_generator
    (hcent : ∀ X : fixedLieSubalgebra θQ,
      (∀ Y ∈ b ⊓ fixedLieSubalgebra θQ, ⁅(X : Q), Y⁆ = 0) ↔ (X : Q) ∈ b)
    (i : a.root)
    (hmax : ∀ j, ((IsKilling.rootSystem a).posRootForm ℤ).rootLength j ≤
      ((IsKilling.rootSystem a).posRootForm ℤ).rootLength i) :
    let bC := complexifiedLieSubalgebra b
    let : bC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra b
    let : IsKilling ℂ (ℂ ⊗[ℝ] Q) := isKilling_complexification
    ∃ (k : K) (d : Q ≃ₗ⁅ℝ⁆ Q),
      (∀ X : Q, (d X : L) = LieGroups.lieAdjoint (I := IG) (p k) (X : L)) ∧
      ∃ β : bC.root,
        IsNoncompactImaginaryRoot bC (complexificationLieEquiv θQ) β ∧
        (∀ γ, ((IsKilling.rootSystem bC).posRootForm ℤ).rootLength γ ≤
          ((IsKilling.rootSystem bC).posRootForm ℤ).rootLength β) ∧
        ((IsKilling.coroot β.1 : bC) : ℂ ⊗[ℝ] Q) =
          complexificationLieEquiv d (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ i)) := by
  classical
  intro bC _ _
  obtain ⟨c, b₁, hb₁, _, hb₁C, hc₁, β, _, hcor, _, hNC, hlong⟩ :=
    exists_fundamentalCartan_with_prescribed_maximal_root a θQ ha φ hφ he hτ i hmax
  let : b₁.IsCartanSubalgebra := hb₁
  obtain ⟨k, d, hd, hdb⟩ := exists_compact_maps_ideal_fundamentalCartan
    p hp ρ hρ hρi θ hs hi hpf hrange Q θQ hCartan hθincl b₁ b hc₁ hcent
  have hcomm := commutes_of_original_ideal_adjoint p θ hs hi hpf Q θQ hθincl k d hd
  let dC := complexificationLieEquiv d
  let Θ := complexificationLieEquiv θQ
  let aC := complexifiedLieSubalgebra a
  let : aC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
  let t := aC.map c.toLieHom
  let : t.IsCartanSubalgebra := isCartanSubalgebra_map_lieEquiv aC c
  have htmap : t.map dC.toLieHom = bC := by
    change ((complexifiedLieSubalgebra a).map c.toLieHom).map
      (complexificationLieEquiv d).toLieHom = complexifiedLieSubalgebra b
    rw [← hb₁C, ← complexifiedLieSubalgebra_map_lieEquiv b₁ d, hdb]
  obtain ⟨E, hcorE, _, hlength, hsign⟩ :=
    Langlands.RootData.exists_rootPairingEquiv_preserving_involution_signs
      t bC dC Θ (complexificationLieEquiv_commutes θQ d hcomm) htmap
  refine ⟨k, d, hd, E.indexEquiv β, ?_, ?_, ?_⟩
  · apply (isNoncompactImaginaryRoot_iff_rootSpace_sign bC Θ _).mpr
    simpa only [neg_one_smul] using
      (hsign β (-1)).mp (by simpa only [neg_one_smul] using hNC)
  · intro γ
    obtain ⟨δ, rfl⟩ := E.indexEquiv.surjective γ
    rw [← hlength δ, ← hlength β]
    exact hlong δ
  · exact (hcorE β).trans (congrArg dC hcor)

include hp hρ hρi hs hi hpf hrange hCartan hθincl ha hφ he hτ in
/-- Every original noncompact long imaginary coroot is conjugate to an
original normalized split generator, up to sign, by the same original compact group.

Blueprint: unitary_shimura.original_ideal_long_coroot_comparison
-/
theorem exists_compact_ideal_conjugates_long_noncompact_coroot
    [HasCentralRadical ℝ L]
    (hZ : ∀ Z ∈ center ℝ L, mulAutDifferential θ hs hi Z = -Z)
    (hθ : IsCartanInvolution (derivedLieEquiv (mulAutDifferential θ hs hi))) :
    let bC := complexifiedLieSubalgebra b
    let : bC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra b
    let : IsKilling ℂ (ℂ ⊗[ℝ] Q) := isKilling_complexification
    ∀ β : bC.root,
      (∀ γ, ((IsKilling.rootSystem bC).posRootForm ℤ).rootLength γ ≤
        ((IsKilling.rootSystem bC).posRootForm ℤ).rootLength β) →
      IsNoncompactImaginaryRoot bC (complexificationLieEquiv θQ) β →
      ∃ (k : K) (d : Q ≃ₗ⁅ℝ⁆ Q),
        (∀ X : Q, (d X : L) = LieGroups.lieAdjoint (I := IG) (p k) (X : L)) ∧
        ∃ α : a.root,
          complexificationLieEquiv d ((IsKilling.coroot β.1 : bC) : ℂ ⊗[ℝ] Q) =
            Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ α) ∨
          complexificationLieEquiv d ((IsKilling.coroot β.1 : bC) : ℂ ⊗[ℝ] Q) =
            -(Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ α)) := by
  classical
  intro bC _ _ β hmax hNC
  let : HasCentralRadical ℝ Q := hasCentralRadical_of_radical_le ℝ Q (by
    rw [radical_eq_bot]
    exact bot_le)
  obtain ⟨H₀, hH₀⟩ := exists_element_centralizer_eq_of_splitCartan a
    (fun X Y ↦ congrArg Subtype.val (trivial_lie_zero a a X Y))
  obtain ⟨H, X, Y, ht, hH, hXY, hT, hline⟩ :=
    exists_real_sl2Triple_of_maximal_noncompact_imaginaryCoroot
      b β ((IsKilling.rootSystem bC).posRootForm ℤ) hmax θQ hCartan hNC.2
  obtain ⟨k, d, hd, hcomm, hda⟩ := exists_compact_ideal_adjoint_mem_splitCartan
    p hp ρ hρ hρi θ hs hi hpf hrange hZ hθ Q θQ hθincl a ha H₀ hH₀ H hH
  let H' : a := ⟨d H, hda⟩
  have ht' : IsSl2Triple (H' : Q) (d X) (d Y) := by
    refine ⟨fun hz ↦ ht.h_ne_zero (d.injective (hz.trans d.map_zero.symm)), ?_, ?_, ?_⟩
    · rw [← d.map_lie, ht.lie_e_f]
    · change ⁅d H, d X⁆ = _
      rw [← d.map_lie, ht.lie_h_e_nsmul, map_nsmul]
    · change ⁅d H, d Y⁆ = _
      rw [← d.map_lie, ht.lie_h_f_nsmul, map_neg, map_nsmul]
  have hXY' : θQ (d X) = -d Y := by rw [hcomm, hXY, map_neg]
  have hline' (W : Q) (hW : ⁅(H' : Q), W⁆ = (2 : ℝ) • W) :
      ∃ r : ℝ, r • d X = W := by
    have hW' : ⁅H, d.symm W⁆ = (2 : ℝ) • d.symm W := by
      apply d.injective
      change d ⁅H, d.symm W⁆ = d ((2 : ℝ) • d.symm W)
      rw [d.map_lie, map_smul, d.apply_symm_apply]
      exact hW
    obtain ⟨r, hr⟩ := hline (d.symm W) hW'
    exact ⟨r, by rw [← map_smul, hr, d.apply_symm_apply]⟩
  obtain ⟨α, hz⟩ := exists_normalizedRootGenerator_eq_or_eq_neg_of_sl2Triple
    a θQ hCartan.1 ha φ hφ he hτ H' (d X) (d Y) ht' hXY' hline'
  refine ⟨k, d, hd, α, ?_⟩
  rw [hT, complexificationLieEquiv_tmul, map_sub]
  exact hz.imp (congrArg (fun W : Q ↦ Complex.I ⊗ₜ[ℝ] W))
    (fun h ↦ (congrArg (fun W : Q ↦ Complex.I ⊗ₜ[ℝ] W) h).trans
      (TensorProduct.tmul_neg _ _))

end Langlands.RealCoveringGroups
