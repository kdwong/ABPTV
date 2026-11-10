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

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
private theorem eigenspace_ad_coroot_two_eq_rootSpace_of_isG2
    [FiniteDimensional ℂ L] [IsKilling ℂ L]
    (b : LieSubalgebra ℂ L) [b.IsCartanSubalgebra] (β : b.root)
    [(IsKilling.rootSystem b).IsG2] :
    (LieAlgebra.ad ℂ L ((IsKilling.coroot β.1 : b) : L)).eigenspace 2 =
      (rootSpace b (β.1 : b → ℂ)).toSubmodule := by
  classical
  let P := IsKilling.rootSystem b
  let H : b := IsKilling.coroot β.1
  let N : LieSubmodule ℂ b L :=
    { (LieAlgebra.ad ℂ L (H : L)).eigenspace 2 with
      lie_mem := by
        intro h x hx
        have hx' : ⁅(H : L), x⁆ = (2 : ℂ) • x := Module.End.mem_eigenspace_iff.mp hx
        apply Module.End.mem_eigenspace_iff.mpr
        change ⁅(H : L), ⁅(h : L), x⁆⁆ = (2 : ℂ) • ⁅(h : L), x⁆
        have hcomm : ⁅(H : L), (h : L)⁆ = 0 := by
          exact congrArg Subtype.val (trivial_lie_zero b b H h)
        rw [leibniz_lie, hcomm, zero_lie, zero_add, hx', lie_smul] }
  change N.toSubmodule = _
  apply le_antisymm
  · change N ≤ rootSpace b (β.1 : b → ℂ)
    rw [LieModule.eq_iSup_inf_genWeightSpace (N := N)]
    apply iSup_le
    intro χ x hx
    obtain ⟨hxN, hxχ⟩ := hx
    by_cases hx0 : x = 0
    · simp [hx0]
    have hval : χ H = 2 := smul_left_injective ℂ hx0
      ((IsKilling.lie_eq_smul_of_mem_rootSpace hxχ H).symm.trans
        (Module.End.mem_eigenspace_iff.mp hxN))
    have hχ : χ.IsNonZero := by
      intro hz
      have hzH : χ H = 0 := congrFun hz H
      rw [hzH] at hval
      norm_num at hval
    let δ : b.root := ⟨χ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hχ⟩⟩
    have hδα : P.pairingIn ℤ δ β = 2 := by
      have h := (P.algebraMap_pairingIn ℤ δ β).trans hval
      apply FaithfulSMul.algebraMap_injective ℤ ℂ
      simpa using h
    have hδ : P.root δ = P.root β := by
      by_contra hd
      have hn : P.root δ ≠ -P.root β := by
        intro he
        have hv : χ H = -(2 : ℂ) := by
          change P.root δ H = _
          rw [he, LinearMap.neg_apply]
          exact congrArg Neg.neg (P.pairing_same β)
        rw [hval] at hv
        norm_num at hv
      have hbad := RootPairing.IsG2.pairingIn_mem_zero_one_three P δ β hd hn
      norm_num [hδα] at hbad
    have hδβ := P.root.injective hδ
    have hχβ : χ = β.1 := congrArg Subtype.val hδβ
    exact hχβ ▸ hxχ
  · intro x hx
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅(H : L), x⁆ = (2 : ℂ) • x
    exact (IsKilling.lie_eq_smul_of_mem_rootSpace hx H).trans (by
      dsimp only [H]
      rw [IsKilling.root_apply_coroot (b.isNonZero_coe_root β)])

end Complex

section Real
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
private theorem exists_real_sl2Triple_of_g2_noncompact_imaginaryCoroot
    [FiniteDimensional ℝ L] [LieAlgebra.IsSemisimple ℝ L] [IsKilling ℂ (ℂ ⊗[ℝ] L)]
    (b : LieSubalgebra ℝ L) [(complexifiedLieSubalgebra b).IsCartanSubalgebra]
    (β : (complexifiedLieSubalgebra b).root)
    [(IsKilling.rootSystem (complexifiedLieSubalgebra b)).IsG2]
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : IsCartanInvolution θ)
    (hNC : ∀ z ∈ rootSpace (complexifiedLieSubalgebra b) (β.1 : _ → ℂ),
      complexificationLieEquiv θ z = -z) :
    ∃ H X Y : L, IsSl2Triple H X Y ∧ θ H = -H ∧ θ X = -Y ∧
      ((IsKilling.coroot β.1 : complexifiedLieSubalgebra b) : ℂ ⊗[ℝ] L) =
        Complex.I ⊗ₜ[ℝ] (X - Y) ∧
      ∀ W : L, ⁅H, W⁆ = (2 : ℝ) • W → ∃ r : ℝ, r • X = W := by
  let C := ℂ ⊗[ℝ] L
  let a := complexifiedLieSubalgebra b
  let : LieAlgebra ℚ C := LieAlgebra.RestrictScalars.lieAlgebra ℚ ℂ C
  let T : C := ((IsKilling.coroot β.1 : a) : C)
  obtain ⟨u, v, Z, hu, hv, hT, ht, he, hf⟩ :=
    exists_normalized_conjugate_root_triple b β θ hθ hNC
  let E := (1 : ℂ) ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v
  let F := (1 : ℂ) ⊗ₜ[ℝ] u - Complex.I ⊗ₜ[ℝ] v
  let E' := (-Complex.I) • E
  let F' := Complex.I • F
  have hβ : (β.1 : a → ℂ) ≠ 0 := a.isNonZero_coe_root β
  have hE' : E' ∈ rootSpace a (β.1 : a → ℂ) := (rootSpace a _).smul_mem _ he
  have hF' : F' ∈ rootSpace a (-(β.1 : a → ℂ)) := (rootSpace a _).smul_mem _ hf
  have hTe : ⁅T, E'⁆ = (2 : ℂ) • E' := by
    exact (IsKilling.lie_eq_smul_of_mem_rootSpace hE' (IsKilling.coroot β.1)).trans
      (by rw [IsKilling.root_apply_coroot hβ])
  have hTf : ⁅T, F'⁆ = (-2 : ℂ) • F' := by
    exact (IsKilling.lie_eq_smul_of_mem_rootSpace hF' (IsKilling.coroot β.1)).trans
      (by change (-β.1 (IsKilling.coroot β.1)) • F' = _; rw [IsKilling.root_apply_coroot hβ])
  have hEF : ⁅E', F'⁆ = T := by
    calc
      ⁅E', F'⁆ = ⁅E, F⁆ := by
        dsimp only [E', F']
        rw [smul_lie (-Complex.I) E (Complex.I • F), lie_smul Complex.I E F,
          smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
      _ = T := ht.lie_e_f.trans hT.symm
  obtain ⟨c, hc, _, _⟩ := exists_lieEquiv_cayley_of_sl2Triple E' F' T
    (LieAlgebra.isNilpotent_ad_of_mem_rootSpace a hβ hE')
    (LieAlgebra.isNilpotent_ad_of_mem_rootSpace a (neg_ne_zero.mpr hβ) hF')
    hTe hTf hEF
  have hc' : c T = (1 : ℂ) ⊗ₜ[ℝ] ((2 : ℝ) • u) := by
    rw [hc]
    dsimp only [E', F', E, F]
    simp only [smul_sub, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, neg_one_smul,
      sub_neg_eq_add, two_smul, TensorProduct.tmul_add]
    abel
  have hline : Module.finrank ℂ ((LieAlgebra.ad ℂ C T).eigenspace 2) = 1 := by
    rw [eigenspace_ad_coroot_two_eq_rootSpace_of_isG2 a β]
    exact IsKilling.finrank_rootSpace_eq_one β.1 hβ
  obtain ⟨X, Y, ht', hXY, hZ⟩ :=
    exists_real_sl2Triple_of_conjugate_complex_sl2Triple θ u v Z hu hv ht
  refine ⟨(2 : ℝ) • u, X, Y, ht', ?_, hXY, hT.trans ?_, ?_⟩
  · rw [map_smul, hu, smul_neg]
  · rw [hZ]
  · intro W hW
    exact exists_real_smul_of_complex_ad_eigenspace _ X W ht'.e_ne_zero
      (ht'.lie_h_e_smul ℝ) hW T c hc' hline


end Real

set_option backward.isDefEq.respectTransparency false in
private theorem cartanInvolution_of_intertwining_lieEquiv
    {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℝ L₁] [FiniteDimensional ℝ L₁]
    [LieAlgebra.IsSemisimple ℝ L₁]
    [LieRing L₂] [LieAlgebra ℝ L₂] [FiniteDimensional ℝ L₂]
    [LieAlgebra.IsSemisimple ℝ L₂]
    (e : L₁ ≃ₗ⁅ℝ⁆ L₂) (ϑ : L₁ ≃ₗ⁅ℝ⁆ L₁) (θ : L₂ ≃ₗ⁅ℝ⁆ L₂)
    (hθ : IsCartanInvolution θ) (he : ∀ x, e (ϑ x) = θ (e x)) :
    IsCartanInvolution ϑ := by
  constructor
  · intro x
    exact e.injective ((he (ϑ x)).trans ((congrArg θ (he x)).trans (hθ.1 (e x))))
  · intro x hx
    have hxe : e x ≠ 0 := fun hz ↦ hx (e.injective (hz.trans e.map_zero.symm))
    have h := hθ.2 (e x) hxe
    change 0 < -killingForm ℝ L₂ (e x) (θ (e x)) at h
    change 0 < -killingForm ℝ L₁ x (ϑ x)
    rw [← LieAlgebra.killingForm_of_equiv_apply e x (ϑ x), he]
    exact h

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
    exists_real_sl2Triple_of_g2_noncompact_imaginaryCoroot b β ϑ hCartan hNC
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
