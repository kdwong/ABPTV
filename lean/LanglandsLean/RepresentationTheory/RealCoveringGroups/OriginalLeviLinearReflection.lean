import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSphericalSimpleRootReflection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviPositiveRootCoordinates
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviReflectionCoordinates
import LanglandsLean.RepresentationTheory.RealCoveringGroups.IwasawaInclusionDifferentials

/-! # Simple reflections on the linear imaginary-parameter Levi -/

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
/-- A retained ambient simple reflection identifies the distinguished spherical
subquotients of the linear Levi at the original and reflected parameters.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem jointCompactTypeSubquotientsEquivalent_linearLevi_simpleReflection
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
    (i : {α : a₀.root // (ν₀ (IsKilling.coroot α.1)).im = 0})
    (hSimple : IsAddIndecomposable (fun α : a₀.root ↦ (α.1 : a₀ →ₗ[ℝ] ℝ))
      {α : a₀.root | 0 < α.1 H} i.1)
    (r : ℝ → K)
    (hr : IsNormalizedRootRotation (IG := 𝓘(ℝ, EG)) (IK := 𝓘(ℝ, EK))
      K.subtype (φ (ι i)) r)
    (hpi : r Real.pi ∈ B.comap K.subtype)
    (hconj : ∀ x : B.comap K.subtype,
      (∀ t : ℝ, r t * (x : K) = (x : K) * r t) ∨
      (∀ t : ℝ, r t * (x : K) = (x : K) * r (-t)))
    (Φ : RealCoveringGroup.RealSL 2 →* G)
    (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG) ∞ Φ)
    (hdΦ : ∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG) Φ 1 X = φ (ι i) (sl2TangentLieEquiv X))
    (ξ : A →ₗ[ℝ] ℂ) :
    let roots := (Finset.univ.filter (fun α : a₀.root ↦
      0 < α.1 H ∧ (ν₀ (IsKilling.coroot α.1)).im = 0)).image
      (fun α ↦ (α.1 : a₀ →ₗ[ℝ] ℝ).comp c.symm.toLinearMap)
    let η := ξ - ξ (c (IsKilling.coroot i.1.1)) •
      (Algebra.linearMap ℝ ℂ).comp ((i.1.1 : a₀ →ₗ[ℝ] ℝ).comp c.symm.toLinearMap)
    let P := fun ζ ↦ normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA
      (Representation.trivial ℂ M ℂ) roots ζ
    let d := fun ζ ↦ normalizedPrincipalSeriesLieAction 𝓘(ℝ, EG) B K m logA
      (Representation.trivial ℂ M ℂ) roots ζ
    JointCompactTypeSubquotientsEquivalent
      (g := ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, EG) G)
      (W₁ := (P ξ).toSubmodule) (W₂ := (P η).toSubmodule)
      (Representation.trivial ℂ K ℂ) (P ξ).toRepresentation (d ξ)
      (P η).toRepresentation (d η) := by
  intro roots η P d
  have hRegJ (β : a.root) : β.1 (e.symm H) ≠ 0 := by
    obtain ⟨i', rfl⟩ := ι.surjective β
    rw [hι, e.apply_symm_apply]
    exact hreg i'.1
  have hSimpleJ := isAddIndecomposable_imaginaryLevi_of_isAddIndecomposable
    a₀ ν₀ a e ι hι H i hSimple
  have hRoots := imaginaryLevi_positiveRoots_in_cartanCoordinates a₀ ν₀ j hji hj a e he c H
  have hReflect := imaginaryLevi_reflectedParameter_in_cartanCoordinates a₀ a j e he c i.1
    (ι i) (hι i) θ₀ hθ₀ (φ₀ i.1) (hφ₀ _) (hE₀ _) (hτ₀ _)
    (φ (ι i)) (hφj i sl2H) (hH (ι i)) ξ
  have hsum := surjective_tangent_sum_of_smooth_product_factors B K hB hK b k hBK hb hk
  have h := jointCompactTypeSubquotientsEquivalent_original_spherical_simpleReflection
    B K M hM hsq hB hK R hR hRi a ϑ ha φ hφ hH hE hτ (e.symm H) hRegJ hBimage hsum
    m logA hm hlog (e.toLinearEquiv.trans c) hlogCartan b k hBK hb hk (ι i) hSimpleJ
    r hr hpi hconj Φ hΦ hdΦ ξ
  dsimp only at hRoots hReflect h
  rw [hReflect, hRoots] at h
  exact h

end Langlands.RealCoveringGroups
