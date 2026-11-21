import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealCoveringRankOneLieIntertwining
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRankOneMultiplicityScalars
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRealRankOneIntegral
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalRankOneWeights

/-!
# The original rank-one intertwiner and its scalar continuation

The home entry is `unitary_shimura.normalized_rank_one_scalars`.
For the actual covering group, the original normalized principal series,
and every positive real coroot parameter, construct a joint compact and
complex Lie intertwiner normalized to the identity on the inducing type.
On every actual absolute-weight Cartan multiplicity space, construct its
meromorphic scalar continuation and prove the original Frobenius comparison.
Both signed minimal weights and all nonnegative integral shifts are included.
-/

noncomputable section

open LieAlgebra LieModule MeasureTheory
open scoped ContDiff Manifold TensorProduct Classical

namespace Langlands.RealCoveringGroups

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [Group G] [TopologicalSpace G] [ChartedSpace H G] :
    FiniteDimensional ℝ (GroupLieAlgebra I G) := by
  change FiniteDimensional ℝ E
  infer_instance

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 7900000 in
/-- The original normalized joint rank-one integral and its meromorphic
scalar action on every absolute-weight multiplicity space exist with
the product of ABPTV Lemma 13.13.

Blueprint: unitary_shimura.normalized_rank_one_scalars
-/
theorem exists_original_rankOne_intertwiner_and_scalar_continuation
    {E EG EB EK G G₀ A M V D U : Type*}
    [AddCommGroup U] [Module ℂ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
    [Group G₀] [TopologicalSpace G₀] [T2Space G₀] [ChartedSpace EG G₀]
    [LieGroup 𝓘(ℝ, EG) ∞ G₀]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [Group M] [TopologicalSpace M] [DiscreteTopology M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V] [CompleteSpace V]
    [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]
    (B K : Subgroup G) [Finite (B.comap K.subtype)]
    [ChartedSpace EB B] [LieGroup 𝓘(ℝ, EB) ∞ B]
    [ChartedSpace EK K] [LieGroup 𝓘(ℝ, EK) ∞ K]
    (hB : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, E) ∞ B.subtype)
    (hK : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, E) ∞ K.subtype)
    (b : G → B) (k : G → K) (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (hb : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EB) ∞ b)
    (hk : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EK) ∞ k)
    (q : G →* G₀) (hq : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, EG) ∞ q)
    (e : GroupLieAlgebra 𝓘(ℝ, E) G ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG) G₀)
    (he : ∀ X, e X = LieGroups.homLieDifferential (I := 𝓘(ℝ, E)) (J := 𝓘(ℝ, EG)) q X)
    (R : G₀ →* Dˣ) (hR : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, D) ∞ R) (hRi : Function.Injective R)
    [HasCentralRadical ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G₀)]
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G₀))
    [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra 𝓘(ℝ, EG) G₀)]
    (ϑ : GroupLieAlgebra 𝓘(ℝ, EG) G₀ ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG) G₀)
    (ha : ∀ X : a, ϑ (X : GroupLieAlgebra 𝓘(ℝ, EG) G₀) =
      -(X : GroupLieAlgebra 𝓘(ℝ, EG) G₀))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG) G₀)
    (hφ : ∀ α, φ α ≠ 0) (hH : ∀ α, φ α sl2H ∈ a)
    (hE : ∀ α, φ α sl2E ∈ weightSpace (GroupLieAlgebra 𝓘(ℝ, EG) G₀) (α.1 : a → ℝ))
    (hτ : ∀ α X, φ α (sl2NegativeTranspose X) = ϑ (φ α X))
    (H₀ : a) (hreg : ∀ β : a.root, β.1 H₀ ≠ 0)
    (hBimage : (LieGroups.homLieDifferential (I := 𝓘(ℝ, EB)) (J := 𝓘(ℝ, EG))
      (q.comp B.subtype)).toLinearMap.range = a.toSubmodule ⊔
      (⨆ β : {β : a.root // 0 < β.1 H₀}, (rootSpace a (β.1.1 : a → ℝ)).toSubmodule))
    (m : B →* M) (hm : Continuous m) (logA : B →* Multiplicative A)
    (δ : Representation ℂ M V) (μ : Representation ℂ K V)
    (hlogM : logA.comp (K.subtype.subgroupComap B) = 1)
    (hres : δ.comp (m.comp (K.subtype.subgroupComap B)) =
      μ.comp (B.comap K.subtype).subtype)
    (hlog : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun y : B ↦ (logA y).toAdd))
    (c₀ : a ≃ₗ[ℝ] A)
    (hlogCartan : ∀ (Y : GroupLieAlgebra 𝓘(ℝ, EB) B)
      (hY : mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) (q.comp B.subtype) 1 Y ∈ a),
      mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, A) (fun y : B ↦ (logA y).toAdd) 1 Y =
        c₀ ⟨mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) (q.comp B.subtype) 1 Y, hY⟩)
    (α : a.root)
    (hSimple : IsAddIndecomposable (fun β : a.root ↦ (β.1 : a →ₗ[ℝ] ℝ))
      {β : a.root | 0 < β.1 H₀} α)
    (r : ℝ → K)
    (hr : IsNormalizedRootRotation (IG := 𝓘(ℝ, EG)) (IK := 𝓘(ℝ, EK))
      (q.comp K.subtype) (φ α) r)
    (hpi : r Real.pi ∈ B.comap K.subtype)
    (hconj : ∀ x : B.comap K.subtype,
      (∀ t : ℝ, r t * (x : K) = (x : K) * r t) ∨
      (∀ t : ℝ, r t * (x : K) = (x : K) * r (-t)))
    (hμ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, EK)) (inferInstance : Module.Finite ℂ V) μ)
    (h4 : r (4 * Real.pi) = 1)
    (hlevel : ∀ z, (imaginaryFiniteRepresentationDifferential inferInstance μ hμ
      (rootCompactGenerator (I := 𝓘(ℝ, EK)) r hr.2.1)).HasEigenvalue z → ‖z‖ ≤ 1 / 2)
    (h2 : r (2 * Real.pi) = 1 ∨ ∀ v : V, μ (r (2 * Real.pi)) v = -v)
    (Φ : RealCoveringGroup.RealSL 2 →* G₀)
    (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG) ∞ Φ)
    (hdΦ : ∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG) Φ 1 X = φ α (sl2TangentLieEquiv X))
    (ν : A →ₗ[ℝ] ℂ) {s : ℝ} (hs : 0 < s)
    (hν : ν (c₀ ⟨φ α sl2H, hH α⟩) = (s : ℂ)) :
    let roots := (Finset.univ.filter (fun β : a.root ↦ 0 < β.1 H₀)).image
      (fun β ↦ (β.1 : a →ₗ[ℝ] ℝ).comp c₀.symm.toLinearMap)
    let Hα := c₀ ⟨φ α sl2H, hH α⟩
    let αA := (α.1 : a →ₗ[ℝ] ℝ).comp c₀.symm.toLinearMap
    let η := ν - ν Hα • (Algebra.linearMap ℝ ℂ).comp αA
    let P := normalizedPrincipalSeries 𝓘(ℝ, E) B K m logA δ roots ν
    let Q := normalizedPrincipalSeries 𝓘(ℝ, E) B K m logA δ roots η
    let dP := normalizedPrincipalSeriesLieAction 𝓘(ℝ, E) B K m logA δ roots ν
    let dQ := normalizedPrincipalSeriesLieAction 𝓘(ℝ, E) B K m logA δ roots η


    ∃ κ : ℝ, (κ = 0 ∨ κ = 1 / 2) ∧ centeredSineKernelMoment s κ ≠ 0 ∧
      ∃ T : Representation.IntertwiningMap P.toRepresentation Q.toRepresentation,
        (∀ (f : P.toSubmodule) (u : K), (T f).val.val (u : G) =
          (centeredSineKernelMoment s κ)⁻¹ • μ (r (-(Real.pi / 2)))
            (∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (s - 1) : ℝ) : ℂ) •
              f.val.val ((r t * u : K) : G))) ∧
        (∀ (X : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G) (f : P.toSubmodule),
          T (dP X f) = dQ X (T f)) ∧
        (∀ (f : P.toSubmodule) (g : Q.toSubmodule) (w : V),
          (∀ u : K, f.val.val (u : G) = μ u w) →
          (∀ u : K, g.val.val (u : G) = μ u w) → T f = g) ∧
        ∀ (τ : Representation ℂ K U) (κ' : ℝ), κ' = κ ∨ κ' = -κ → ∀ n : ℕ,
          let S := absoluteRotationWeightSubrepresentation
            (B.comap K.subtype) τ r hconj (κ' + 2 * (n : ℝ))
          let H := Representation.IntertwiningMap S.toRepresentation
            (μ.comp (B.comap K.subtype).subtype)
          ∃ R : ℂ → Module.End ℂ H,
            (∀ (φ : H) (v : S.toSubmodule),
              MeromorphicOn (fun z ↦ (R z φ) v) Set.univ) ∧
            (∀ (t : ℝ), 0 < t → ∀ (φ : H) (v : S.toSubmodule),
              (R (t : ℂ) φ) v =
                (centeredSineKernelMoment t κ')⁻¹ • μ (r (-(Real.pi / 2)))
                  (∫ x in (0 : ℝ)..Real.pi, ((Real.sin x ^ (t - 1) : ℝ) : ℂ) •
                    φ ⟨τ (r x) v, rotation_apply_mem_absoluteRotationWeightSpace
                      τ r _ x v v.property⟩)) ∧
            (∀ z : ℂ, R z = rankOneScalarProduct ((1 + κ' : ℝ) : ℂ) z n • 1) ∧
            ∀ (φ : H)
              (Φ : Representation.IntertwiningMap
                (τ.comp (B.comap K.subtype).subtype)
                (μ.comp (B.comap K.subtype).subtype))
              (F : Representation.IntertwiningMap τ P.toRepresentation),
              (∀ u : S.toSubmodule, Φ u = φ u) →
              (∀ u : U, Φ u = (F u).val.val (1 : G)) →
              ∀ v : S.toSubmodule,
                ((T.comp F) v).val.val (1 : G) = (R (s : ℂ) φ) v := by
  intro roots Hα αA η P Q dP dQ
  obtain ⟨κ, hκ, hweights⟩ := exists_pseudospherical_rankOne_minimal_weights
    inferInstance μ hμ r hr.1 hr.2.1 hr.2.2.1 h4 hlevel h2
  have habs : |κ| < 1 := by rcases hκ with rfl | rfl <;> norm_num
  obtain ⟨T, hT, hμT⟩ := exists_original_normalized_real_rankOne_compact_integral
    B K m logA hm hlog δ μ hlogM hres b k hBK hb hk roots r hr.1.continuous hr.2.1
      hr.2.2.1 hpi hconj hs habs hweights ν η
  refine ⟨κ, hκ, centeredSineKernelMoment_ne_zero hs habs, T, hT, ?_, hμT, ?_⟩
  · let L : V →ₗ[ℂ] V := (centeredSineKernelMoment s κ)⁻¹ • μ (r (-(Real.pi / 2)))
    apply covering_real_rankOne_integral_intertwines_lieAction
      B K hB hK b k hBK hb hk q hq e he R hR hRi a ϑ ha φ hφ hH hE hτ H₀ hreg hBimage
      m hm logA δ hlog c₀ hlogCartan α hSimple r hr Φ hΦ hdΦ ν hs hν L T
    intro f
    simpa only [L, LinearMap.smul_apply, mul_one, Subgroup.coe_one] using hT f (1 : K)
  · intro τ κ' hsign n S H
    have hκ' : κ' = 0 ∨ κ' = 1 / 2 ∨ κ' = -(1 / 2) := by
      rcases hsign with rfl | rfl <;> rcases hκ with rfl | rfl <;> norm_num
    have hweights' : ∀ w : V, ∃ w₁ w₂ : V, w = w₁ + w₂ ∧
        (∀ t : ℝ, μ (r t) w₁ =
          Complex.exp (((κ' * t : ℝ) : ℂ) * Complex.I) • w₁) ∧
        ∀ t : ℝ, μ (r t) w₂ =
          Complex.exp (((-κ' * t : ℝ) : ℂ) * Complex.I) • w₂ := by
      rcases hsign with rfl | rfl
      · exact hweights
      · intro w
        obtain ⟨w₁, w₂, he, h₁, h₂⟩ := hweights w
        exact ⟨w₂, w₁, he.trans (add_comm _ _), h₂, by simpa only [neg_neg] using h₁⟩
    obtain ⟨R, hmer, hreal, hformula, _⟩ :=
      exists_normalized_rankOne_absoluteWeight_intertwiner
        (B.comap K.subtype) r hpi hconj τ μ hκ' hweights' n
    refine ⟨R, hmer, hreal, hformula, ?_⟩
    intro ψ Ψ F hΨ hF v
    have hnorm : centeredSineKernelMoment s κ' = centeredSineKernelMoment s κ := by
      rcases hsign with rfl | rfl
      · rfl
      · exact centeredSineKernelMoment_neg s κ
    have hkernel : ∀ (f : P.toSubmodule) (u : K), (T f).val.val (u : G) =
        (centeredSineKernelMoment s κ')⁻¹ • μ (r (-(Real.pi / 2)))
          (∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (s - 1) : ℝ) : ℂ) •
            f.val.val ((r t * u : K) : G)) := by
      simpa only [hnorm] using hT
    rw [hformula]
    change ((T.comp F) v).val.val (1 : G) =
      rankOneScalarProduct ((1 + κ' : ℝ) : ℂ) (s : ℂ) n • ψ v
    rw [← hΨ v]
    exact normalizedPrincipalSeries_rankOne_absoluteWeight_scalar 𝓘(ℝ, E)
      B K m logA δ roots ν η τ μ r hpi hs hκ' hweights' n T F Ψ hF hkernel v v.property

end Langlands.RealCoveringGroups
