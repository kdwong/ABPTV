import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviGenuineReflection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalImaginaryWeylGeneration

/-! # Negative-conjugate parameters on the genuine Levi -/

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
set_option maxHeartbeats 4200000 in
set_option linter.unusedSectionVars false in
/-- The genuine Levi quotients at a parameter with dominant imaginary part
and its negative conjugate are equivalent when they are in the same
ambient Weyl orbit.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem jointCompactTypeSubquotientsEquivalent_genuineLevi_negConj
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
    (b₀ : (IsKilling.rootSystem a₀).Base)
    (hSimple : ∀ i ∈ b₀.support, IsAddIndecomposable
      (fun α : a₀.root ↦ (α.1 : a₀ →ₗ[ℝ] ℝ)) {α : a₀.root | 0 < α.1 H} i)
    (ξ : A →ₗ[ℝ] ℂ) (hν₀ : ν₀ = ξ.comp c.toLinearMap)
    (hdom : ∀ i ∈ b₀.support, 0 ≤ (ξ (c (IsKilling.coroot i.1))).im)
    (w : (IsKilling.rootSystem a₀).weylGroup) :
    let : MulAction (IsKilling.rootSystem a₀).weylGroup (A →ₗ[ℝ] ℂ) :=
      originalComplexInducingParameterAction a₀ c
    let roots := (Finset.univ.filter (fun α : a₀.root ↦
      0 < α.1 H ∧ (ν₀ (IsKilling.coroot α.1)).im = 0)).image
      (fun α ↦ (α.1 : a₀ →ₗ[ℝ] ℝ).comp c.symm.toLinearMap)
    let η := -(Complex.conjAe.toLinearEquiv.toLinearMap.comp ξ)
    let L' := ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, EH) Ghat
    let P := fun ζ : A →ₗ[ℝ] ℂ ↦ normalizedPrincipalSeries 𝓘(ℝ, EH)
      (C.preimage B) (C.preimage (cartanFixedSubgroup θ)) m logA δ roots ζ
    let d := fun ζ : A →ₗ[ℝ] ℂ ↦ normalizedPrincipalSeriesLieAction 𝓘(ℝ, EH)
      (C.preimage B) (C.preimage (cartanFixedSubgroup θ)) m logA δ roots ζ
    ξ = w • η →
    JointCompactTypeSubquotientsEquivalent
      (g := L') (W₁ := (P ξ).toSubmodule) (W₂ := (P η).toSubmodule)
      μ (P ξ).toRepresentation (d ξ) (P η).toRepresentation (d η) := by
  intro _ roots η L' P d hw
  let : DiscreteTopology (C.preimage (compactCartanIntersection θ B)) := Finite.instDiscreteTopology
  have hμOrbit : ∀ v : V, ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, V) ∞
      (fun u : C.preimage (cartanFixedSubgroup θ) ↦ μ u v) :=
    (isSmoothFiniteRepresentation_iff_contMDiff _ μ (LinearEquiv.refl ℂ V)).mp hμ
  have hDist (ζ : A →ₗ[ℝ] ℂ) : HasDistinguishedJointTypeSubquotient
      (g := L') (W := (P ζ).toSubmodule) μ (P ζ).toRepresentation (d ζ) :=
    exists_distinguished_normalizedPrincipalSeries 𝓘(ℝ, EH)
      (C.preimage B) (C.preimage (cartanFixedSubgroup θ)) 𝓘(ℝ, EB) 𝓘(ℝ, EK)
      m logA δ roots ζ hK b k hBK hb hk
      (fun v ↦ contMDiff_normalizedInducingRepresentation 𝓘(ℝ, EB)
        m logA δ roots ζ hm hlog v) μ hμOrbit hlogM hres
  have hsimp (i : a₀.root) (hi : i ∈ b₀.support)
      (hz : (ξ (c (IsKilling.coroot i.1))).im = 0) (ζ : A →ₗ[ℝ] ℂ) :
      let ζ' := ζ - ζ (c (IsKilling.coroot i.1)) •
        (Algebra.linearMap ℝ ℂ).comp ((i.1 : a₀ →ₗ[ℝ] ℝ).comp c.symm.toLinearMap)
      JointCompactTypeSubquotientsEquivalent
        (g := L') (W₁ := (P ζ).toSubmodule) (W₂ := (P ζ').toSubmodule)
        μ (P ζ).toRepresentation (d ζ) (P ζ').toRepresentation (d ζ') := by
    have hzi : (ν₀ (IsKilling.coroot i.1)).im = 0 := by
      rw [hν₀]
      exact hz
    exact jointCompactTypeSubquotientsEquivalent_genuineLevi_simpleReflection C hC B θ
      hs hsi a ha φ rot hR Φ hΦ hdΦ hAcomm R hlin hlininj hB hK a₀ ν₀ j hji hj e he ι hι
      θ₀ hθ₀ φ₀ hφ₀ hE₀ hτ₀ hφj H hreg hBimage m hm logA hlog c hlogCartan δ μ
      hμ hlevel hgen hlogM hres b k hBK hb hk ⟨i, hzi⟩ (hSimple i hi) ζ
  let W : (A →ₗ[ℝ] ℂ) → Type _ := fun ζ ↦ (P ζ).toSubmodule
  let : ∀ ζ, AddCommGroup (W ζ) := fun ζ ↦ Submodule.addCommGroup (P ζ).toSubmodule
  let : ∀ ζ, Module ℂ (W ζ) := fun ζ ↦ Submodule.module (P ζ).toSubmodule
  exact jointCompactTypeSubquotientsEquivalent_negConj_of_imaginaryLevi_reflections
    (g := L') a₀ c ξ b₀ hdom μ W (fun ζ ↦ (P ζ).toRepresentation) d hDist hsimp w hw

end Covering

end Langlands.RealCoveringGroups
