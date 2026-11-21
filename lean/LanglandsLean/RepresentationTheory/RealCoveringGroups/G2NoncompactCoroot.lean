import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanInvolutionEquiv
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExceptionalIdealRootGeometry
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanInvolution
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveredImaginaryCorootConjugacy
import Mathlib.LinearAlgebra.RootSystem.Finite.G2

/-!
# Noncompact imaginary coroots in type G2

Home node: `unitary_shimura.g2_noncompact_coroot_conjugacy`.
-/

noncomputable section

open scoped ContDiff Manifold TensorProduct Matrix Matrix.Norms.Operator
open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance {G E : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] :
    FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) :=
  inferInstanceAs (FiniteDimensional ℝ E)

section Complex
variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]


end Complex

section Real
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]


end Real


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- Every noncompact imaginary coroot of a type-G2 Cartan is conjugate, up to sign,
to an original normalized split generator under the compact identity component of
the original smooth central double cover.

Blueprint: unitary_shimura.g2_noncompact_coroot_conjugacy
-/
theorem exists_preimageIdentity_conjugates_g2_noncompact_coroot
    {G D E F : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [T2Space D]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace F D] [LieGroup 𝓘(ℝ, F) ∞ D]
    (C : RealCoveringGroup.AlgebraicDoubleCover D G)
    (hC : IsLieGroupDoubleCover (IG := 𝓘(ℝ, F)) (IE := 𝓘(ℝ, E)) C)
    (θ : MulAut D) (hs : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ θ)
    (hi : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ θ.symm)
    [CompactSpace (cartanFixedSubgroup θ)]
    {n : ℕ} (ρ : D →* (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (hρ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ ρ)
    (hρi : Function.Injective ρ)
    [IsKilling ℝ (GroupLieAlgebra 𝓘(ℝ, F) D)]
    [IsKilling ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)]
    (hθ : IsCartanInvolution (mulAutDifferential θ hs hi))
    (ϑ : GroupLieAlgebra 𝓘(ℝ, E) G ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, E) G)
    (hϑ : ∀ x, doubleCoverDifferential hC (ϑ x) =
      mulAutDifferential θ hs hi (doubleCoverDifferential hC x))
    (a b : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra 𝓘(ℝ, E) G)]
    [(complexifiedLieSubalgebra b).IsCartanSubalgebra]
    [IsKilling ℂ (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G)]
    (ha : ∀ x : a, ϑ (x : GroupLieAlgebra 𝓘(ℝ, E) G) = -(x : _))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, E) G)
    (hφ : ∀ j, φ j ≠ 0)
    (he : ∀ j : a.root, φ j sl2E ∈ weightSpace (GroupLieAlgebra 𝓘(ℝ, E) G) (j.1 : a → ℝ))
    (hτ : ∀ j X, φ j (sl2NegativeTranspose X) = ϑ (φ j X))
    (β : (complexifiedLieSubalgebra b).root)
    [(IsKilling.rootSystem (complexifiedLieSubalgebra b)).IsG2]
    (hNC : ∀ z ∈ rootSpace (complexifiedLieSubalgebra b) (β.1 : _ → ℂ),
      complexificationLieEquiv ϑ z = -z) :
    ∃ u : C.preimage (cartanFixedSubgroup θ),
      u ∈ connectedComponent (1 : C.preimage (cartanFixedSubgroup θ)) ∧
      ∃ α : a.root,
        let T := ((IsKilling.coroot β.1 : complexifiedLieSubalgebra b) :
          ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G)
        let A := complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := 𝓘(ℝ, E)) (u : G))
        let Z := Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ α)
        A T = Z ∨ A T = -Z := by
  let I := 𝓘(ℝ, E)
  let L := GroupLieAlgebra I G
  let e := doubleCoverDifferential hC
  let θd := mulAutDifferential θ hs hi
  have hCartan : IsCartanInvolution ϑ :=
    cartanInvolution_of_intertwining_lieEquiv e ϑ θd hθ hϑ
  let : HasCentralRadical ℝ L :=
    hasCentralRadical_of_radical_le ℝ _ (by rw [radical_eq_bot]; exact bot_le)
  obtain ⟨H₀, hH₀⟩ := exists_element_centralizer_eq_of_splitCartan a
    (fun x y ↦ congrArg Subtype.val (trivial_lie_zero a a x y))
  obtain ⟨H, X, Y, ht, hH, hXY, hT, hline⟩ :=
    exists_real_sl2Triple_of_g2_noncompact_imaginaryCoroot_intrinsic b β ϑ hCartan hNC
  obtain ⟨u, hu, hua⟩ :=
    exists_preimageIdentity_lieAdjoint_mem_of_splitCartan C hC θ hs hi ρ hρ hρi
      hθ ϑ hϑ a ha H₀ hH₀ H hH
  let A := LieGroups.lieAdjointEquiv (I := I) (u : G)
  have hAd (x : L) : e (A x) =
      LieGroups.lieAdjoint (I := 𝓘(ℝ, F)) (C.proj (u : G)) (e x) := by
    exact LieGroups.homLieDifferential_adjoint C.proj hC.2 (u : G) x
  have hcomm (x : L) : ϑ (A x) = A (ϑ x) := by
    apply e.injective
    have hgθ : θ (C.proj (u : G)) = C.proj (u : G) :=
      (mem_cartanFixedSubgroup θ (C.proj (u : G))).mp u.property
    have hd := LieGroups.homLieDifferential_adjoint θ.toMonoidHom hs
      (C.proj (u : G)) (e x)
    change θd (LieGroups.lieAdjoint (I := 𝓘(ℝ, F)) (C.proj (u : G)) (e x)) =
      LieGroups.lieAdjoint (I := 𝓘(ℝ, F)) (θ (C.proj (u : G))) (θd (e x)) at hd
    rw [hgθ] at hd
    calc
      e (ϑ (A x)) = θd (e (A x)) := hϑ _
      _ = θd (LieGroups.lieAdjoint (I := 𝓘(ℝ, F)) (C.proj (u : G)) (e x)) :=
        congrArg θd (hAd x)
      _ = LieGroups.lieAdjoint (I := 𝓘(ℝ, F)) (C.proj (u : G)) (θd (e x)) := hd
      _ = LieGroups.lieAdjoint (I := 𝓘(ℝ, F)) (C.proj (u : G)) (e (ϑ x)) :=
        congrArg (fun z ↦ LieGroups.lieAdjoint (I := 𝓘(ℝ, F)) (C.proj (u : G)) z)
          (hϑ x).symm
      _ = e (A (ϑ x)) := (hAd (ϑ x)).symm
  let H' : a := ⟨A H, hua⟩
  have ht' : IsSl2Triple (H' : L) (A X) (A Y) := by
    refine ⟨fun hz ↦ ht.h_ne_zero (A.injective (hz.trans A.map_zero.symm)), ?_, ?_, ?_⟩
    · rw [← A.map_lie, ht.lie_e_f]
    · change ⁅A H, A X⁆ = _
      rw [← A.map_lie, ht.lie_h_e_nsmul, map_nsmul]
    · change ⁅A H, A Y⁆ = _
      rw [← A.map_lie, ht.lie_h_f_nsmul, map_neg, map_nsmul]
  have hXY' : ϑ (A X) = -A Y := by rw [hcomm, hXY, map_neg]
  have hline' (W : L) (hW : ⁅(H' : L), W⁆ = (2 : ℝ) • W) :
      ∃ r : ℝ, r • A X = W := by
    have hW' : ⁅H, A.symm W⁆ = (2 : ℝ) • A.symm W := by
      apply A.injective
      change A ⁅H, A.symm W⁆ = A ((2 : ℝ) • A.symm W)
      rw [A.map_lie, map_smul, A.apply_symm_apply]
      exact hW
    obtain ⟨r, hr⟩ := hline (A.symm W) hW'
    exact ⟨r, by rw [← map_smul, hr, A.apply_symm_apply]⟩
  obtain ⟨α, hz⟩ := exists_normalizedRootGenerator_eq_or_eq_neg_of_sl2Triple
    a ϑ hCartan.1 ha φ hφ he hτ H' (A X) (A Y) ht' hXY' hline'
  refine ⟨u, hu, α, ?_⟩
  dsimp only
  rw [hT, complexificationLieEquiv_tmul, map_sub]
  rcases hz with hz | hz
  · exact Or.inl (congrArg (fun V : L ↦ Complex.I ⊗ₜ[ℝ] V) hz)
  · exact Or.inr (by rw [hz, TensorProduct.tmul_neg])

end Langlands.RealCoveringGroups
