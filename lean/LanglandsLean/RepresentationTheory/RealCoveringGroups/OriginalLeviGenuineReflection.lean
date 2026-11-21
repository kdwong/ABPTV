import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalGenuineSimpleRootReflection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviPositiveRootCoordinates
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviReflectionCoordinates
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviDistinguishedComparison

/-! # Genuine simple reflections on the imaginary-parameter Levi -/

noncomputable section

open LieAlgebra LieModule
open scoped ContDiff Manifold TensorProduct Classical

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [ChartedSpace E G] :
    FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) :=
  inferInstanceAs (FiniteDimensional ℝ E)

section Covering
variable {EG EH EB EK ET G Ghat A V D : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
  [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
  [NormedAddCommGroup EH] [NormedSpace ℝ EH] [CompleteSpace EH] [FiniteDimensional ℝ EH]
  [Group Ghat] [TopologicalSpace Ghat] [T2Space Ghat]
  [ChartedSpace EH Ghat] [LieGroup 𝓘(ℝ, EH) ∞ Ghat]
  [HasCentralRadical ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)]
  (C : RealCoveringGroup.AlgebraicDoubleCover G Ghat)
  (hC : IsLieGroupDoubleCover (IE := 𝓘(ℝ, EH)) (IG := 𝓘(ℝ, EG)) C)
  (B : Subgroup G) (θ : MulAut G)

variable [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  [ChartedSpace EB (C.preimage B)] [LieGroup 𝓘(ℝ, EB) ∞ (C.preimage B)]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [ChartedSpace EK (C.preimage (cartanFixedSubgroup θ))] [LieGroup 𝓘(ℝ, EK) ∞ (C.preimage (cartanFixedSubgroup θ))] [CompactSpace (C.preimage (cartanFixedSubgroup θ))]
  [NormedAddCommGroup ET] [NormedSpace ℝ ET] [CompleteSpace ET]
  [ChartedSpace ET (borelThetaIntersection θ B)]
  [LieGroup 𝓘(ℝ, ET) ∞ (borelThetaIntersection θ B)]
  [Finite (C.preimage (compactCartanIntersection θ B))]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V] [CompleteSpace V]
  [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]

include hC in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- For the normalized genuine Levi family, a retained ambient simple
reflection compares the distinguished quotients at the ambient reflected
parameter and with the retained ambient positive-root forms.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem jointCompactTypeSubquotientsEquivalent_genuineLevi_simpleReflection
    (hs : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EG) ∞ θ)
    (hsi : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EG) ∞ θ.symm)
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)) [a.IsCartanSubalgebra]
    (ha : ∀ X : a, mulAutDifferential θ hs hsi (X : GroupLieAlgebra 𝓘(ℝ, EG) G) = -X)
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG) G)
    (rot : a.root → ℝ → (C.preimage (cartanFixedSubgroup θ)))
    (hR : IsNormalizedRootFamily (IG := 𝓘(ℝ, EG)) (IK := 𝓘(ℝ, EK)) (IA := 𝓘(ℝ, ET))
      C B (cartanFixedSubgroup θ) (compactCartanIntersection θ B) θ hs hsi a φ rot)
    (Φ : a.root → RealCoveringGroup.RealSL 2 →* G)
    (hΦ : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG) ∞ (Φ α))
    (hdΦ : ∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG) (Φ α) 1 X = φ α (sl2TangentLieEquiv X))
    (hAcomm : ∀ u v : borelThetaIntersection θ B, Commute (u : G) (v : G))
    (R : G →* Dˣ) (hlin : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, D) ∞ R) (hlininj : Function.Injective R)
    (hB : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, EH) ∞ (C.preimage B).subtype)
    (hK : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, EH) ∞ (C.preimage (cartanFixedSubgroup θ)).subtype)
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
      (C.proj.comp (C.preimage B).subtype)).toLinearMap.range = a.toSubmodule ⊔
      (⨆ β : {β : a.root // 0 < β.1 (e.symm H)}, (rootSpace a (β.1.1 : a → ℝ)).toSubmodule))
    (m : (C.preimage B) →* (C.preimage (compactCartanIntersection θ B))) (hm : Continuous m) (logA : (C.preimage B) →* Multiplicative A)
    (hlog : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun y : (C.preimage B) ↦ (logA y).toAdd))
    (c : a₀ ≃ₗ[ℝ] A)
    (hlogCartan : ∀ (Y : GroupLieAlgebra 𝓘(ℝ, EB) (C.preimage B))
      (hY : mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) (C.proj.comp (C.preimage B).subtype) 1 Y ∈ a),
      mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, A) (fun y : (C.preimage B) ↦ (logA y).toAdd) 1 Y =
        (e.toLinearEquiv.trans c) ⟨mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) (C.proj.comp (C.preimage B).subtype) 1 Y, hY⟩)
    (δ : Representation ℂ (C.preimage (compactCartanIntersection θ B)) V) (μ : Representation ℂ (C.preimage (cartanFixedSubgroup θ)) V)

    [Representation.IsIrreducible μ]
    [Representation.IsIrreducible (μ.comp
      ((C.preimage B).comap (C.preimage (cartanFixedSubgroup θ)).subtype).subtype)]
    [Nontrivial V]
    (hμ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, EK)) (inferInstance : Module.Finite ℂ V) μ)
    (hlevel : HasRepresentationLevelAtMost inferInstance μ hμ (compactRootVectors hR) (1 / 2))
    (hgen : (preimageCover C (cartanFixedSubgroup θ)).IsGenuine μ)
    (hlogM : logA.comp ((C.preimage (cartanFixedSubgroup θ)).subtype.subgroupComap (C.preimage B)) = 1)
    (hres : δ.comp (m.comp ((C.preimage (cartanFixedSubgroup θ)).subtype.subgroupComap (C.preimage B))) = μ.comp ((C.preimage B).comap (C.preimage (cartanFixedSubgroup θ)).subtype).subtype)
    (b : Ghat → (C.preimage B)) (k : Ghat → (C.preimage (cartanFixedSubgroup θ))) (hBK : ∀ g, (b g : Ghat) * (k g : Ghat) = g)
    (hb : ContMDiff 𝓘(ℝ, EH) 𝓘(ℝ, EB) ∞ b) (hk : ContMDiff 𝓘(ℝ, EH) 𝓘(ℝ, EK) ∞ k)
    (i : {α : a₀.root // (ν₀ (IsKilling.coroot α.1)).im = 0})
    (hSimple : IsAddIndecomposable (fun α : a₀.root ↦ (α.1 : a₀ →ₗ[ℝ] ℝ))
      {α : a₀.root | 0 < α.1 H} i.1)
    (ξ : A →ₗ[ℝ] ℂ) :
    let roots := (Finset.univ.filter (fun α : a₀.root ↦
      0 < α.1 H ∧ (ν₀ (IsKilling.coroot α.1)).im = 0)).image
      (fun α ↦ (α.1 : a₀ →ₗ[ℝ] ℝ).comp c.symm.toLinearMap)
    let η := ξ - ξ (c (IsKilling.coroot i.1.1)) •
      (Algebra.linearMap ℝ ℂ).comp ((i.1.1 : a₀ →ₗ[ℝ] ℝ).comp c.symm.toLinearMap)
    let L' := ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, EH) Ghat
    let P := fun ζ : A →ₗ[ℝ] ℂ ↦ normalizedPrincipalSeries 𝓘(ℝ, EH)
      (C.preimage B) (C.preimage (cartanFixedSubgroup θ)) m logA δ roots ζ
    let d := fun ζ : A →ₗ[ℝ] ℂ ↦ normalizedPrincipalSeriesLieAction 𝓘(ℝ, EH)
      (C.preimage B) (C.preimage (cartanFixedSubgroup θ)) m logA δ roots ζ
    JointCompactTypeSubquotientsEquivalent
      (g := L') (W₁ := (P ξ).toSubmodule) (W₂ := (P η).toSubmodule)
      μ (P ξ).toRepresentation (d ξ) (P η).toRepresentation (d η) := by
  intro roots η L' P d
  let : IsTriangularizable ℝ a (GroupLieAlgebra 𝓘(ℝ, EG) G) := hR.2.2.2.2.1
  have hRegJ (β : a.root) : β.1 (e.symm H) ≠ 0 := by
    obtain ⟨j', rfl⟩ := ι.surjective β
    rw [hι, e.apply_symm_apply]
    exact hreg j'.1
  have hSimpleJ := isAddIndecomposable_imaginaryLevi_of_isAddIndecomposable
    a₀ ν₀ a e ι hι H i hSimple
  have hRoots := imaginaryLevi_positiveRoots_in_cartanCoordinates a₀ ν₀ j hji hj a e he c H
  have hReflect := imaginaryLevi_reflectedParameter_in_cartanCoordinates a₀ a j e he c i.1
    (ι i) (hι i) θ₀ hθ₀ (φ₀ i.1) (hφ₀ _) (hE₀ _) (hτ₀ _)
    (φ (ι i)) (hφj i sl2H) (hR.2.2.2.2.2 (ι i)).1.2.2.1 ξ
  have h := exists_equiv_original_genuine_simple_root_subquotients C hC B θ hs hsi
    a ha φ rot hR Φ hΦ hdΦ hAcomm R hlin hlininj hB hK (e.symm H) hRegJ hBimage
    m hm logA hlog (e.toLinearEquiv.trans c) hlogCartan δ μ hμ hlevel hgen hlogM hres
    b k hBK hb hk (ι i) hSimpleJ ξ
  dsimp only at hRoots hReflect h
  rw [hReflect, hRoots] at h
  exact h

end Covering

end Langlands.RealCoveringGroups
