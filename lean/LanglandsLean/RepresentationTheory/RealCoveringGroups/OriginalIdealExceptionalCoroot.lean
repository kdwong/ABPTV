import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalIdealOddShortCoroot
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalIdealCartanType
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExceptionalIdealRootGeometry
import LanglandsLean.AlgebraicGroups.RootData.StandardTypeCoordinates

/-!
# Original exceptional ideal coroot converses

Home node: unitary_shimura.original_ideal_exceptional_comparisons.
The original group and its compact connected source are unchanged.
Draft: verification is deferred until all remaining proofs are written.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open LieAlgebra LieModule
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

local instance originalIdealExceptionalCorootRegularity :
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

local instance originalIdealExceptionalCorootTargetFinite : FiniteDimensional ℝ L := by
  change FiniteDimensional ℝ EG
  infer_instance

variable (p : K →* G) (hp : ContMDiff IK IG ∞ p)
  (ρ : G →* Aˣ) (hρ : ContMDiff IG 𝓘(ℝ, A) ∞ ρ) (hρi : Function.Injective ρ)
  (θ : MulAut G) (hs : ContMDiff IG IG ∞ θ) (hi : ContMDiff IG IG ∞ θ.symm)
  (hpf : ∀ k, θ (p k) = p k)
  (hrange : LinearMap.range (LieGroups.homLieHom p hp).toLinearMap =
    (fixedLieSubalgebra (mulAutDifferential θ hs hi)).toSubmodule)
  (Q : LieIdeal ℝ (GroupLieAlgebra IG G)) [IsKilling ℝ Q] [LieAlgebra.IsSemisimple ℝ Q]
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

set_option maxHeartbeats 800000 in
include hp hρ hρi hs hi hpf hrange hCartan hθincl ha hφ he hτ in
/-- Every original G2 noncompact imaginary coroot is conjugate to an
original normalized split generator, up to sign, by the same original compact group.

Blueprint: unitary_shimura.original_ideal_exceptional_comparisons
-/
theorem exists_compact_ideal_conjugates_g2_noncompact_coroot
    [HasCentralRadical ℝ L]
    (hZ : ∀ Z ∈ center ℝ L, mulAutDifferential θ hs hi Z = -Z)
    (hθ : IsCartanInvolution (derivedLieEquiv (mulAutDifferential θ hs hi))) :
    let bC := complexifiedLieSubalgebra b
    let : bC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra b
    let : IsKilling ℂ (ℂ ⊗[ℝ] Q) := isKilling_complexification
    ∀ _ : (IsKilling.rootSystem bC).IsG2, ∀ β : bC.root,
      IsNoncompactImaginaryRoot bC (complexificationLieEquiv θQ) β →
      ∃ (k : K) (d : Q ≃ₗ⁅ℝ⁆ Q),
        (∀ X : Q, (d X : L) = LieGroups.lieAdjoint (I := IG) (p k) (X : L)) ∧
        ∃ α : a.root,
          complexificationLieEquiv d ((IsKilling.coroot β.1 : bC) : ℂ ⊗[ℝ] Q) =
            Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ α) ∨
          complexificationLieEquiv d ((IsKilling.coroot β.1 : bC) : ℂ ⊗[ℝ] Q) =
            -(Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ α)) := by
  classical
  intro bC _ _ hG2 β hNC
  let : (IsKilling.rootSystem bC).IsG2 := hG2
  let : HasCentralRadical ℝ Q := hasCentralRadical_of_radical_le ℝ Q (by
    rw [radical_eq_bot]
    exact bot_le)
  obtain ⟨H₀, hH₀⟩ := exists_element_centralizer_eq_of_splitCartan a
    (fun X Y ↦ congrArg Subtype.val (trivial_lie_zero a a X Y))
  obtain ⟨H, X, Y, ht, hH, hXY, hT, hline⟩ :=
    exists_real_sl2Triple_of_g2_noncompact_imaginaryCoroot_intrinsic
      b β θQ hCartan hNC.2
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


set_option maxHeartbeats 800000 in
include hp hρ hρi hs hi hpf hrange hCartan hθincl ha hφ he hτ in
/-- Every noncompact coroot in original odd B is an original compact conjugate,
up to sign, of an original normalized split generator. Coordinates are derived.

Blueprint: unitary_shimura.original_ideal_exceptional_comparisons
-/
theorem exists_compact_ideal_conjugates_odd_b_noncompact_coroot
    [HasCentralRadical ℝ L] [(IsKilling.rootSystem a).IsIrreducible]
    (hZ : ∀ Z ∈ center ℝ L, mulAutDifferential θ hs hi Z = -Z)
    (hθ : IsCartanInvolution (derivedLieEquiv (mulAutDifferential θ hs hi)))
    (hbStable : ∀ X ∈ b, θQ X ∈ b)
    (hcent : ∀ X : fixedLieSubalgebra θQ,
      (∀ Y ∈ b ⊓ fixedLieSubalgebra θQ, ⁅(X : Q), Y⁆ = 0) ↔ (X : Q) ∈ b)
    (Δ : (IsKilling.rootSystem a).Base) {m : ℕ} (hm : 0 < m)
    (ht : TauCeti.HasCartanType (IsKilling.rootSystem a) Δ (.B (2 * m + 1))) :
    let bC := complexifiedLieSubalgebra b
    let : bC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra b
    let : IsKilling ℂ (ℂ ⊗[ℝ] Q) := isKilling_complexification
    ∀ β : bC.root, IsNoncompactImaginaryRoot bC (complexificationLieEquiv θQ) β →
      ∃ (α : a.root) (k : K) (d : Q ≃ₗ⁅ℝ⁆ Q),
        (∀ X : Q, (d X : L) = LieGroups.lieAdjoint (I := IG) (p k) (X : L)) ∧
        (((IsKilling.coroot β.1 : bC) : ℂ ⊗[ℝ] Q) =
            complexificationLieEquiv d (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ α)) ∨
          ((IsKilling.coroot β.1 : bC) : ℂ ⊗[ℝ] Q) =
            -complexificationLieEquiv d (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ α))) := by
  classical
  intro bC _ _ β hβ
  by_cases hmax : ∀ γ, ((IsKilling.rootSystem bC).posRootForm ℤ).rootLength γ ≤
      ((IsKilling.rootSystem bC).posRootForm ℤ).rootLength β
  · obtain ⟨u, d, hd, α, hz⟩ := exists_compact_ideal_conjugates_long_noncompact_coroot
      p hp ρ hρ hρi θ hs hi hpf hrange Q θQ hCartan hθincl a ha φ hφ he hτ b
        hZ hθ β hmax hβ
    have hdinv (X : Q) : (d.symm X : L) =
        LieGroups.lieAdjoint (I := IG) (p u⁻¹) (X : L) := by
      calc
        (d.symm X : L) = LieGroups.lieAdjoint (I := IG) (p u⁻¹)
            (LieGroups.lieAdjoint (I := IG) (p u) (d.symm X : L)) := by
          rw [← ContinuousLinearMap.comp_apply, ← LieGroups.lieAdjoint_mul,
            map_inv, inv_mul_cancel, LieGroups.lieAdjoint_one]
          rfl
        _ = LieGroups.lieAdjoint (I := IG) (p u⁻¹) (X : L) := by
          rw [← hd, d.apply_symm_apply]
    have hcancel (T : ℂ ⊗[ℝ] Q) :
        complexificationLieEquiv d.symm (complexificationLieEquiv d T) = T := by
      induction T using TensorProduct.induction_on with
      | zero => simp
      | tmul c X => simp only [complexificationLieEquiv_tmul, d.symm_apply_apply]
      | add T U hT hU => simp only [map_add, hT, hU]
    refine ⟨α, u⁻¹, d.symm, hdinv, ?_⟩
    rcases hz with hz | hz
    · exact Or.inl ((hcancel _).symm.trans (congrArg (complexificationLieEquiv d.symm) hz))
    · exact Or.inr ((hcancel _).symm.trans
        ((congrArg (complexificationLieEquiv d.symm) hz).trans (map_neg _ _)))
  · have hshort : ∃ γ, ((IsKilling.rootSystem bC).posRootForm ℤ).rootLength β <
        ((IsKilling.rootSystem bC).posRootForm ℤ).rootLength γ := by
      obtain ⟨γ, hγ⟩ := not_forall.mp hmax
      exact ⟨γ, lt_of_not_ge hγ⟩
    let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    obtain ⟨coords, scale, hscale, hroots, hform⟩ :=
      Langlands.RootData.exists_canonical_coordinates_of_hasCartanType_B_odd
        (IsKilling.rootSystem a) Δ hm ht
    exact exists_compact_ideal_conjugates_odd_b_noncompact_short_coroot
      p hp ρ hρ hρi θ hs hi hpf hrange Q θQ hCartan hθincl a ha φ hφ he hτ
        b hcent hbStable coords scale hscale (by
          intro i j
          by_cases hij : i = j <;> simpa only [hij, ↓reduceIte] using hform i j)
        hroots β hβ.2 hshort

end Langlands.RealCoveringGroups
