import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviLinearReflection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalImaginaryWeylGeneration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalPrincipalSeriesGlobalFactors

/-! # Negative-conjugate parameters on the linear Levi -/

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
/-- The distinguished spherical subquotients of the linear Levi at a
parameter and its negative conjugate are isomorphic when the imaginary
part is dominant and the parameters are in the same ambient Weyl orbit.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem jointCompactTypeSubquotientsEquivalent_linearLevi_negConj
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
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
    (a₀ : LieSubalgebra ℝ L) [a₀.IsCartanSubalgebra] [IsTriangularizable ℝ a₀ L]
    (ν₀ : a₀ →ₗ[ℝ] ℂ)
    (j : GroupLieAlgebra 𝓘(ℝ, EG) G →ₗ⁅ℝ⁆ L) (hji : Function.Injective j)
    (hj : j.toLinearMap.range = (imaginaryParameterCentralizer a₀ ν₀).toSubmodule)
    (e : a ≃ₗ⁅ℝ⁆ a₀) (he : ∀ x : a, j (x : GroupLieAlgebra 𝓘(ℝ, EG) G) = (e x : L))
    (ι : {α : a₀.root // (ν₀ (IsKilling.coroot α.1)).im = 0} ≃ a.root)
    (hι : ∀ i x, (ι i).1 x = i.1.1 (e x))
    (θ₀ : L ≃ₗ⁅ℝ⁆ L) (hθ₀ : ∀ x : a₀, θ₀ (x : L) = -(x : L))
    (φ₀ : a₀.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hφ₀ : ∀ α, φ₀ α ≠ 0)
    (hE₀ : ∀ α, φ₀ α sl2E ∈ weightSpace L (α.1 : a₀ → ℝ))
    (hτ₀ : ∀ α X, φ₀ α (sl2NegativeTranspose X) = θ₀ (φ₀ α X))
    (hφj : ∀ i X, j (φ (ι i) X) = φ₀ i.1 X)
    (H : a₀) (hreg : ∀ β : a₀.root, β.1 H ≠ 0)
    (hBimage : (LieGroups.homLieDifferential (I := 𝓘(ℝ, EB)) (J := 𝓘(ℝ, EG))
      B.subtype).toLinearMap.range = a.toSubmodule ⊔
        (⨆ β : {β : a.root // 0 < β.1 (e.symm H)},
          (rootSpace a (β.1.1 : a → ℝ)).toSubmodule))
    (m : B →* M) (logA : B →* Multiplicative A) (hm : Continuous m)
    (hlog : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun y : B ↦ (logA y).toAdd))
    (c : a₀ ≃ₗ[ℝ] A)
    (hlogCartan : ∀ (Y : GroupLieAlgebra 𝓘(ℝ, EB) B)
      (hY : mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) B.subtype 1 Y ∈ a),
      mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, A) (fun y : B ↦ (logA y).toAdd) 1 Y =
        (e.toLinearEquiv.trans c) ⟨mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) B.subtype 1 Y, hY⟩)
    (b : G → B) (k : G → K) (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (hb : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EB) ∞ b)
    (hk : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EK) ∞ k)
    (b₀ : (IsKilling.rootSystem a₀).Base)
    (hSimple : ∀ i ∈ b₀.support, IsAddIndecomposable
      (fun α : a₀.root ↦ (α.1 : a₀ →ₗ[ℝ] ℝ)) {α : a₀.root | 0 < α.1 H} i)
    (r : {α : a₀.root // (ν₀ (IsKilling.coroot α.1)).im = 0} → ℝ → K)
    (hr : ∀ i, IsNormalizedRootRotation (IG := 𝓘(ℝ, EG)) (IK := 𝓘(ℝ, EK))
      K.subtype (φ (ι i)) (r i))
    (hpi : ∀ i, r i Real.pi ∈ B.comap K.subtype)
    (hconj : ∀ i (x : B.comap K.subtype),
      (∀ t : ℝ, r i t * (x : K) = (x : K) * r i t) ∨
      (∀ t : ℝ, r i t * (x : K) = (x : K) * r i (-t)))
    (Φ : {α : a₀.root // (ν₀ (IsKilling.coroot α.1)).im = 0} →
      RealCoveringGroup.RealSL 2 →* G)
    (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG) ∞ (Φ i))
    (hdΦ : ∀ i (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG) (Φ i) 1 X = φ (ι i) (sl2TangentLieEquiv X))
    (ξ : A →ₗ[ℝ] ℂ) (hν₀ : ν₀ = ξ.comp c.toLinearMap)
    (hdom : ∀ i ∈ b₀.support, 0 ≤ (ξ (c (IsKilling.coroot i.1))).im)
    (w : (IsKilling.rootSystem a₀).weylGroup) :
    let : MulAction (IsKilling.rootSystem a₀).weylGroup (A →ₗ[ℝ] ℂ) :=
      originalComplexInducingParameterAction a₀ c
    let roots := (Finset.univ.filter (fun α : a₀.root ↦
      0 < α.1 H ∧ (ν₀ (IsKilling.coroot α.1)).im = 0)).image
      (fun α ↦ (α.1 : a₀ →ₗ[ℝ] ℝ).comp c.symm.toLinearMap)
    let η := -(Complex.conjAe.toLinearEquiv.toLinearMap.comp ξ)
    let L' := ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, EG) G
    let P := fun ζ ↦ normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA
      (Representation.trivial ℂ M ℂ) roots ζ
    let d := fun ζ ↦ normalizedPrincipalSeriesLieAction 𝓘(ℝ, EG) B K m logA
      (Representation.trivial ℂ M ℂ) roots ζ
    ξ = w • η →
    JointCompactTypeSubquotientsEquivalent
      (g := L') (W₁ := (P ξ).toSubmodule) (W₂ := (P η).toSubmodule)
      (Representation.trivial ℂ K ℂ) (P ξ).toRepresentation (d ξ)
      (P η).toRepresentation (d η) := by
  intro _ roots η L' P d hw
  let μ := Representation.trivial ℂ K ℂ
  have hDist (ζ : A →ₗ[ℝ] ℂ) : HasDistinguishedJointTypeSubquotient
      (g := L') (W := (P ζ).toSubmodule) μ (P ζ).toRepresentation (d ζ) :=
    (normalizedPrincipalSeries_spherical_properties_of_global_factors
      B K M hM hsq m logA hm hlog b k hBK hb hk roots ζ).2.2
  have hsimp (i : a₀.root) (hi : i ∈ b₀.support)
      (hz : (ξ (c (IsKilling.coroot i.1))).im = 0) (ζ : A →ₗ[ℝ] ℂ) :
      let ζ' := ζ - ζ (c (IsKilling.coroot i.1)) •
        (Algebra.linearMap ℝ ℂ).comp ((i.1 : a₀ →ₗ[ℝ] ℝ).comp c.symm.toLinearMap)
      JointCompactTypeSubquotientsEquivalent
        (g := L') (W₁ := (P ζ).toSubmodule) (W₂ := (P ζ').toSubmodule)
        μ (P ζ).toRepresentation (d ζ) (P ζ').toRepresentation (d ζ') := by
    let iJ : {α : a₀.root // (ν₀ (IsKilling.coroot α.1)).im = 0} :=
      ⟨i, by rw [hν₀]; exact hz⟩
    exact jointCompactTypeSubquotientsEquivalent_linearLevi_simpleReflection
      B K M hM hsq hB hK R hR hRi a ϑ ha φ hφ hH hE hτ
      a₀ ν₀ j hji hj e he ι hι θ₀ hθ₀ φ₀ hφ₀ hE₀ hτ₀ hφj H hreg hBimage
      m logA hm hlog c hlogCartan b k hBK hb hk iJ (hSimple i hi)
      (r iJ) (hr iJ) (hpi iJ) (hconj iJ) (Φ iJ) (hΦ iJ) (hdΦ iJ) ζ
  let W : (A →ₗ[ℝ] ℂ) → Type _ := fun ζ ↦ (P ζ).toSubmodule
  let : ∀ ζ, AddCommGroup (W ζ) := fun ζ ↦ Submodule.addCommGroup (P ζ).toSubmodule
  let : ∀ ζ, Module ℂ (W ζ) := fun ζ ↦ Submodule.module (P ζ).toSubmodule
  exact jointCompactTypeSubquotientsEquivalent_negConj_of_imaginaryLevi_reflections
    (g := L') a₀ c ξ b₀ hdom μ W (fun ζ ↦ (P ζ).toRepresentation) d hDist hsimp w hw

end Langlands.RealCoveringGroups
