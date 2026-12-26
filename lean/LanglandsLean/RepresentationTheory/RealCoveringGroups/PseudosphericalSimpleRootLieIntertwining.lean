import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalCompactRankOneIntegral
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealCoveringRankOneLieIntertwining

/-!
# Simple-root Lie intertwining on the covering principal series

The compact integral satisfies the Lie intertwining equations at positive
odd coroot parameters, using the differential of the covering projection
and the normalized inducing logarithm.

Home node: unitary_shimura.pseudospherical_rank_one_weight_coefficients
-/

noncomputable section

open LieAlgebra LieModule MeasureTheory
open scoped ContDiff Manifold TensorProduct Classical

namespace Langlands.RealCoveringGroups

attribute [local instance] finiteDimensionalGroupLieAlgebra

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5700000 in
/-- The quarter-rotation-normalized compact integral is a joint intertwiner
at each positive odd simple-coroot parameter and acts by a nonzero scalar
on the pseudospherical compact type.

Blueprint: unitary_shimura.pseudospherical_rank_one_weight_coefficients
-/
theorem exists_covering_pseudospherical_simple_root_integral_intertwiner
    {E EG EB EK G G₀ A M V D : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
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
    (B K : Subgroup G)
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
    (ν : A →ₗ[ℝ] ℂ) (n : ℕ)
    (hν : ν (c₀ ⟨φ α sl2H, hH α⟩) = ((2 * n + 1 : ℕ) : ℂ)) :
    let roots := (Finset.univ.filter (fun β : a.root ↦ 0 < β.1 H₀)).image
      (fun β ↦ (β.1 : a →ₗ[ℝ] ℝ).comp c₀.symm.toLinearMap)
    let Hα := c₀ ⟨φ α sl2H, hH α⟩
    let αA := (α.1 : a →ₗ[ℝ] ℝ).comp c₀.symm.toLinearMap
    let η := ν - ν Hα • (Algebra.linearMap ℝ ℂ).comp αA
    let P := normalizedPrincipalSeries 𝓘(ℝ, E) B K m logA δ roots ν
    let Q := normalizedPrincipalSeries 𝓘(ℝ, E) B K m logA δ roots η
    let dP := normalizedPrincipalSeriesLieAction 𝓘(ℝ, E) B K m logA δ roots ν
    let dQ := normalizedPrincipalSeriesLieAction 𝓘(ℝ, E) B K m logA δ roots η

    ∃ c : ℂ, c ≠ 0 ∧
      ∃ T : Representation.IntertwiningMap P.toRepresentation Q.toRepresentation,
        (∀ (f : P.toSubmodule) (u : K), (T f).val.val (u : G) =
          μ (r (-(Real.pi / 2))) (∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n) •
            f.val.val ((r t * u : K) : G))) ∧
        (∀ (X : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G) (f : P.toSubmodule),
          T (dP X f) = dQ X (T f)) ∧
        ∀ (f : P.toSubmodule) (g : Q.toSubmodule) (w : V),
          (∀ u : K, f.val.val (u : G) = μ u w) →
          (∀ u : K, g.val.val (u : G) = μ u w) → T f = c • g := by
  intro roots Hα αA η P Q dP dQ
  obtain ⟨c, hc, T, hT, hμT⟩ := exists_pseudospherical_principalSeries_compact_kernel
    B K m logA hm hlog δ μ hlogM hres b k hBK hb hk roots r hr.1 hr.2.1 hr.2.2.1
      hpi hconj hμ h4 hlevel h2 ν η n
  refine ⟨c, hc, T, hT, ?_, hμT⟩
  refine covering_real_rankOne_integral_intertwines_lieAction
    B K hB hK b k hBK hb hk q hq e he R hR hRi a ϑ ha φ hφ hH hE hτ H₀ hreg hBimage
    m hm logA δ hlog c₀ hlogCartan α hSimple r hr Φ hΦ hdΦ ν (oddSineParameter_pos n)
    (by simpa only [oddSineParameter, Complex.ofReal_natCast] using hν)
    (μ (r (-(Real.pi / 2)))) T ?_
  intro f
  simpa only [oddSineParameter_sub_one, Real.rpow_natCast, Complex.ofReal_pow, mul_one,
    Subgroup.coe_one] using hT f (1 : K)

end Langlands.RealCoveringGroups
