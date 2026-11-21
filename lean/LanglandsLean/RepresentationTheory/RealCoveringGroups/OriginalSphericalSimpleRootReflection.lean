import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSimpleRootIntegralIntertwiner
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalCompactLine
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TrivialSphericalPetiteType

/-! # Spherical constituent comparison in a simple root -/

noncomputable section

open LieAlgebra LieModule MeasureTheory
open scoped ContDiff Manifold TensorProduct Classical

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] originalRootFiniteDimensional

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- A positive simple reflection identifies the distinguished spherical
subquotients of the original normalized principal series at every complex
parameter.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem jointCompactTypeSubquotientsEquivalent_original_spherical_simpleReflection
    {EG EB EK G A D : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [FiniteDimensional ℝ EG] [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (B K M : Subgroup G) [Finite M] [CompactSpace K] (hM : M = B ⊓ K)
    (hsq : ∀ x : M, x ^ 2 = 1)
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [ChartedSpace EB B] [LieGroup 𝓘(ℝ, EB) ∞ B]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [ChartedSpace EK K] [LieGroup 𝓘(ℝ, EK) ∞ K]
    (hB : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, EG) ∞ (B.subtype : B → G))
    (hK : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, EG) ∞ (K.subtype : K → G))
    [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]
    (R : G →* Dˣ) (hR : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, D) ∞ R)
    (hRi : Function.Injective R)
    [HasCentralRadical ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)]
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G))
    [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra 𝓘(ℝ, EG) G)]
    (ϑ : GroupLieAlgebra 𝓘(ℝ, EG) G ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG) G)
    (ha : ∀ X : a, ϑ (X : GroupLieAlgebra 𝓘(ℝ, EG) G) =
      -(X : GroupLieAlgebra 𝓘(ℝ, EG) G))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG) G)
    (hφ : ∀ β, φ β ≠ 0) (hH : ∀ β, φ β sl2H ∈ a)
    (hE : ∀ β, φ β sl2E ∈ weightSpace (GroupLieAlgebra 𝓘(ℝ, EG) G) (β.1 : a → ℝ))
    (hτ : ∀ β X, φ β (sl2NegativeTranspose X) = ϑ (φ β X))
    (H₀ : a) (hreg : ∀ β : a.root, β.1 H₀ ≠ 0)
    (hBimage : (LieGroups.homLieDifferential (I := 𝓘(ℝ, EB)) (J := 𝓘(ℝ, EG))
      B.subtype).toLinearMap.range = a.toSubmodule ⊔
        (⨆ β : {β : a.root // 0 < β.1 H₀},
          (rootSpace a (β.1.1 : a → ℝ)).toSubmodule))
    (hsum : Function.Surjective
      ((mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) B.subtype 1).coprod
        (mfderiv 𝓘(ℝ, EK) 𝓘(ℝ, EG) K.subtype 1)))
    (m : B →* M) (logA : B →* Multiplicative A) (hm : Continuous m)
    (hlog : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun y : B ↦ (logA y).toAdd))
    (c₀ : a ≃ₗ[ℝ] A)
    (hlogCartan : ∀ (Y : GroupLieAlgebra 𝓘(ℝ, EB) B)
      (hY : mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) B.subtype 1 Y ∈ a),
      mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, A) (fun b : B ↦ (logA b).toAdd) 1 Y =
        c₀ ⟨mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) B.subtype 1 Y, hY⟩)
    (b : G → B) (k : G → K) (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (hb : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EB) ∞ b)
    (hk : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EK) ∞ k)
    (α : a.root)
    (hSimple : IsAddIndecomposable (fun β : a.root ↦ (β.1 : a →ₗ[ℝ] ℝ))
      {β : a.root | 0 < β.1 H₀} α)
    (r : ℝ → K)
    (hr : IsNormalizedRootRotation (IG := 𝓘(ℝ, EG)) (IK := 𝓘(ℝ, EK))
      K.subtype (φ α) r)
    (hpi : r Real.pi ∈ B.comap K.subtype)
    (hconj : ∀ x : B.comap K.subtype,
      (∀ t : ℝ, r t * (x : K) = (x : K) * r t) ∨
      (∀ t : ℝ, r t * (x : K) = (x : K) * r (-t)))
    (Φ : RealCoveringGroup.RealSL 2 →* G)
    (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG) ∞ Φ)
    (hdΦ : ∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG) Φ 1 X = φ α (sl2TangentLieEquiv X))
    (ν : A →ₗ[ℝ] ℂ) :
    let roots := (Finset.univ.filter (fun β : a.root ↦ 0 < β.1 H₀)).image
      (fun β ↦ (β.1 : a →ₗ[ℝ] ℝ).comp c₀.symm.toLinearMap)
    let Hα := c₀ ⟨φ α sl2H, hH α⟩
    let αA := (α.1 : a →ₗ[ℝ] ℝ).comp c₀.symm.toLinearMap
    let η := ν - ν Hα • (Algebra.linearMap ℝ ℂ).comp αA
    let P := fun ξ ↦ normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA
      (Representation.trivial ℂ M ℂ) roots ξ
    let d := fun ξ ↦ normalizedPrincipalSeriesLieAction 𝓘(ℝ, EG) B K m logA
      (Representation.trivial ℂ M ℂ) roots ξ
    JointCompactTypeSubquotientsEquivalent
      (g := ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, EG) G)
      (W₁ := (P ν).toSubmodule) (W₂ := (P η).toSubmodule)
      (Representation.trivial ℂ K ℂ) (P ν).toRepresentation (d ν)
      (P η).toRepresentation (d η) := by
  intro roots Hα αA η P d
  let I := 𝓘(ℝ, EG)
  let L := ℂ ⊗[ℝ] GroupLieAlgebra I G
  let δ := Representation.trivial ℂ M ℂ
  let μ := Representation.trivial ℂ K ℂ
  let C := B.comap K.subtype
  let : DiscreteTopology M := Finite.instDiscreteTopology
  let : IsTopologicalGroup K := topologicalGroup_of_lieGroup 𝓘(ℝ, EK) ∞
  let : Representation.IsIrreducible μ := trivialComplexRepresentation_irreducible
  let : Representation.IsIrreducible (μ.comp C.subtype) :=
    trivialComplexRepresentation_irreducible
  have hμ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, EK))
      (inferInstance : Module.Finite ℂ ℂ) μ := trivialComplexRepresentation_smooth
  have hres : δ.comp (m.comp (K.subtype.subgroupComap B)) = μ.comp C.subtype := rfl
  have hlogC : logA.comp (K.subtype.subgroupComap B) = 1 := by
    apply MonoidHom.ext
    intro u
    let j := K.subtype.subgroupComap B
    let x : M := ⟨(u : K), by rw [hM]; exact ⟨u.property, (u : K).property⟩⟩
    have h2 : j u ^ 2 = 1 := by
      apply Subtype.ext
      exact congrArg (fun y : M ↦ (y : G)) (hsq x)
    have hadd : (logA (j u)).toAdd + (logA (j u)).toAdd = 0 := by
      have h := congrArg (fun y : B ↦ (logA y).toAdd) h2
      simpa only [pow_two, map_mul, toAdd_mul, map_one, toAdd_one] using h
    have hz : (2 : ℝ) • (logA (j u)).toAdd = 0 := by
      simpa only [two_smul] using hadd
    change (logA (j u)).toAdd = 0
    exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
  let αC := (Algebra.linearMap ℝ ℂ).comp αA
  let slope : A →ₗ[ℝ] ℂ := (1 / 2 : ℝ) • αC
  let z := ν Hα
  let ν₀ := ν - z • slope
  let line (w : ℂ) := ν₀ + w • slope
  obtain ⟨_, _, hreflect, hslope, hline⟩ :=
    original_simple_root_normalized_parameter_coordinates
      a ϑ ha φ hφ hH hE hτ H₀ hreg c₀ α hSimple
  have hslope' : slope Hα = 1 := hslope
  have hν₀ : ν₀ Hα = 0 := by
    change ν Hα - z * slope Hα = 0
    rw [hslope', mul_one, sub_self]
  have hlineOdd (n : ℕ) : line (2 * (n : ℂ) + 1) Hα = ((2 * n + 1 : ℕ) : ℂ) := by
    change ν₀ Hα + (2 * (n : ℂ) + 1) * slope Hα = _
    rw [hν₀, hslope', zero_add, mul_one]
    push_cast
    rfl
  have hlineη (w : ℂ) : line w - line w Hα • αC = line (-w) := by
    have h := (hreflect (line w)).symm.trans ((hline ν₀ hν₀).1 w)
    simpa only [line, neg_smul, sub_eq_add_neg] using h
  have hν : line z = ν := sub_add_cancel ν (z • slope)
  have hη : line (-z) = η := by
    have h := hlineη z
    rw [hν] at h
    exact h.symm
  let OddPair (ξ ξ' : A →ₗ[ℝ] ℂ) : Prop :=
    ∃ c : ℂ, c ≠ 0 ∧
      ∃ T : (P ξ).toRepresentation.IntertwiningMap (P ξ').toRepresentation,
        (∀ (X : L) (f : (P ξ).toSubmodule), T (d ξ X f) = d ξ' X (T f)) ∧
        ∀ (f : (P ξ).toSubmodule) (g : (P ξ').toSubmodule) (v : ℂ),
          (∀ u : K, f.val.val (u : G) = μ u v) →
          (∀ u : K, g.val.val (u : G) = μ u v) → T f = c • g
  have hOdd (n : ℕ) :
      OddPair (line (2 * (n : ℂ) + 1)) (line (-(2 * (n : ℂ) + 1))) := by
    let w : ℂ := 2 * (n : ℂ) + 1
    let ξ := line w
    let ξ' := ξ - ξ Hα • αC
    have h : OddPair ξ ξ' := by
      obtain ⟨T, hT, hLie, _, hc, _⟩ := exists_original_simple_root_integral_lie_intertwiner
        B K M hM hsq hB hK R hR hRi a ϑ ha φ hφ hH hE hτ H₀ hreg hBimage hsum
          m logA hm hlog c₀ hlogCartan b k hBK hb hk α hSimple r hr hpi hconj
          Φ hΦ hdΦ ξ n (hlineOdd n)
      refine ⟨_, hc, T, hLie, ?_⟩
      intro f g v hf hg
      apply Subtype.ext
      apply restrictCoinduced_injective B K (normalizedInducingRepresentation m logA δ roots ξ')
        (fun y ↦ ⟨b y, k y, hBK y⟩)
      apply Subtype.ext
      funext u
      change (T f).val.val (u : G) =
        (∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n)) * g.val.val (u : G)
      rw [hT]
      simp only [hf, hg, μ, Representation.trivial_apply]
      exact intervalIntegral.integral_mul_const _ _
    exact Eq.mp (congrArg (OddPair ξ) (hlineη w)) h
  let Comparison (ξ ξ' : A →ₗ[ℝ] ℂ) : Prop :=
    JointCompactTypeSubquotientsEquivalent
      (g := L) (W₁ := (P ξ).toSubmodule) (W₂ := (P ξ').toSubmodule)
      μ (P ξ).toRepresentation (d ξ) (P ξ').toRepresentation (d ξ')
  have hComp : Comparison (line z) (line (-z)) :=
    exists_equiv_normalizedPrincipalSeries_compactType_subquotients_of_odd_intertwiners
      B K m logA hm hlog δ μ hμ hlogC hres b k hBK hb hk roots ν₀ slope hOdd z
  exact Eq.mp (congrArg₂ Comparison hν hη) hComp

end Langlands.RealCoveringGroups
