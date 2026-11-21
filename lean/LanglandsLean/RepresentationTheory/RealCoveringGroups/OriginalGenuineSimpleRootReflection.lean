import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalGenuineOddSimpleRootIntertwiner
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalCompactLine

/-!
# Simple reflection for the original genuine distinguished constituent

The original inducing coordinates identify the simple reflection with
reversal along a complex line. The integral intertwiner at positive odd
parameters then gives the comparison throughout that line.
-/

noncomputable section

open LieAlgebra LieModule MeasureTheory
open scoped ContDiff Manifold TensorProduct Classical

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local instance genuineReflectionRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance genuineReflectionTangentFiniteDimensional {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [ChartedSpace E G] :
    FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) := by
  change FiniteDimensional ℝ E
  infer_instance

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
set_option maxHeartbeats 2200000 in
/-- The simple reflection in a positive simple root identifies the
irreducible subquotients containing the prescribed genuine compact type.

Blueprint: unitary_shimura.pseudospherical_compact_type_coefficients
-/
theorem exists_equiv_original_genuine_simple_root_subquotients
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
    (H₀ : a) (hreg : ∀ β : a.root, β.1 H₀ ≠ 0)
    (hBimage : (LieGroups.homLieDifferential (I := 𝓘(ℝ, EB)) (J := 𝓘(ℝ, EG))
      (C.proj.comp (C.preimage B).subtype)).toLinearMap.range = a.toSubmodule ⊔
      (⨆ β : {β : a.root // 0 < β.1 H₀}, (rootSpace a (β.1.1 : a → ℝ)).toSubmodule))
    (m : (C.preimage B) →* (C.preimage (compactCartanIntersection θ B))) (hm : Continuous m) (logA : (C.preimage B) →* Multiplicative A)
    (hlog : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun y : (C.preimage B) ↦ (logA y).toAdd))
    (c₀ : a ≃ₗ[ℝ] A)
    (hlogCartan : ∀ (Y : GroupLieAlgebra 𝓘(ℝ, EB) (C.preimage B))
      (hY : mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) (C.proj.comp (C.preimage B).subtype) 1 Y ∈ a),
      mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, A) (fun y : (C.preimage B) ↦ (logA y).toAdd) 1 Y =
        c₀ ⟨mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) (C.proj.comp (C.preimage B).subtype) 1 Y, hY⟩)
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
    (α : a.root)
    (hSimple : IsAddIndecomposable (fun β : a.root ↦ (β.1 : a →ₗ[ℝ] ℝ))
      {β : a.root | 0 < β.1 H₀} α)
    (ν : A →ₗ[ℝ] ℂ) :
    let roots := (Finset.univ.filter (fun β : a.root ↦ 0 < β.1 H₀)).image
      (fun β ↦ (β.1 : a →ₗ[ℝ] ℝ).comp c₀.symm.toLinearMap)
    let Hα := c₀ ⟨φ α sl2H, (hR.2.2.2.2.2 α).1.2.2.1⟩
    let αC := (Algebra.linearMap ℝ ℂ).comp ((α.1 : a →ₗ[ℝ] ℝ).comp c₀.symm.toLinearMap)
    let η := ν - ν Hα • αC
    let L := ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, EH) Ghat
    let P := fun ξ : A →ₗ[ℝ] ℂ ↦ normalizedPrincipalSeries 𝓘(ℝ, EH)
      (C.preimage B) (C.preimage (cartanFixedSubgroup θ)) m logA δ roots ξ
    let ρ := fun ξ ↦ (P ξ).toRepresentation
    let d := fun ξ ↦ normalizedPrincipalSeriesLieAction 𝓘(ℝ, EH)
      (C.preimage B) (C.preimage (cartanFixedSubgroup θ)) m logA δ roots ξ
    JointCompactTypeSubquotientsEquivalent
      (g := L) (W₁ := (P ν).toSubmodule) (W₂ := (P η).toSubmodule)
      μ (ρ ν) (d ν) (ρ η) (d η) := by
  intro roots Hα αC η L P ρ d
  classical
  let Bhat := C.preimage B
  let Khat := C.preimage (cartanFixedSubgroup θ)
  let Mhat := C.preimage (compactCartanIntersection θ B)
  let : IsTopologicalGroup Ghat := topologicalGroup_of_lieGroup 𝓘(ℝ, EH) ∞
  let : IsTopologicalGroup Khat := topologicalGroup_of_lieGroup 𝓘(ℝ, EK) ∞
  let : DiscreteTopology Mhat := Finite.instDiscreteTopology
  let : IsTriangularizable ℝ a (GroupLieAlgebra 𝓘(ℝ, EG) G) := hR.2.2.2.2.1
  let slope : A →ₗ[ℝ] ℂ := (1 / 2 : ℝ) • αC
  let z : ℂ := ν Hα
  let ν₀ : A →ₗ[ℝ] ℂ := ν - z • slope
  let line (w : ℂ) : A →ₗ[ℝ] ℂ := ν₀ + w • slope
  have hcoords := original_simple_root_normalized_parameter_coordinates
    a (mulAutDifferential θ hs hsi) ha φ
      (fun β ↦ (hR.2.2.2.2.2 β).1.2.1)
      (fun β ↦ (hR.2.2.2.2.2 β).1.2.2.1)
      (fun β ↦ (hR.2.2.2.2.2 β).1.2.2.2.1)
      (fun β ↦ (hR.2.2.2.2.2 β).1.2.2.2.2.2)
      H₀ hreg c₀ α hSimple
  obtain ⟨htwo, _, hreflect, hslopeCoord, hline⟩ := hcoords
  have hslope : slope Hα = 1 := hslopeCoord
  have hν₀ : ν₀ Hα = 0 := by
    change ν Hα - z * slope Hα = 0
    rw [hslope, mul_one, sub_self]
  have hlineOdd (n : ℕ) : line (2 * (n : ℂ) + 1) Hα = ((2 * n + 1 : ℕ) : ℂ) := by
    change ν₀ Hα + (2 * (n : ℂ) + 1) * slope Hα = _
    rw [hν₀, hslope, zero_add, mul_one]
    push_cast
    rfl
  have hlineη (w : ℂ) : line w - line w Hα • αC = line (-w) := by
    have h := (hreflect (line w)).symm.trans ((hline ν₀ hν₀).1 w)
    simpa only [line, neg_smul, sub_eq_add_neg] using h
  have hν : line z = ν := by
    change ν - z • slope + z • slope = ν
    exact sub_add_cancel ν (z • slope)
  have hη : line (-z) = η := by
    have h := hlineη z
    rw [hν] at h
    exact h.symm
  let OddPair (ξ ξ' : A →ₗ[ℝ] ℂ) : Prop :=
    ∃ c : ℂ, c ≠ 0 ∧
      ∃ T : (ρ ξ).IntertwiningMap (ρ ξ'),
        (∀ (X : L) (f : (P ξ).toSubmodule), T (d ξ X f) = d ξ' X (T f)) ∧
        ∀ (f : (P ξ).toSubmodule) (g : (P ξ').toSubmodule) (w : V),
          (∀ u : Khat, f.val.val (u : Ghat) = μ u w) →
          (∀ u : Khat, g.val.val (u : Ghat) = μ u w) → T f = c • g
  have hOdd (n : ℕ) :
      OddPair (line (2 * (n : ℂ) + 1)) (line (-(2 * (n : ℂ) + 1))) := by
    let w : ℂ := 2 * (n : ℂ) + 1
    have h : OddPair (line w) (line w - line w Hα • αC) :=
      exists_original_genuine_odd_simple_root_intertwiner
        (C := C) (hC := hC) (B := B) (θ := θ)
        hs hsi a ha φ rot hR Φ hΦ hdΦ hAcomm R hlin hlininj hB hK H₀ hreg hBimage
        m hm logA hlog c₀ hlogCartan δ μ hμ hlevel hgen hlogM hres b k hBK hb hk α hSimple
        (line w) n (hlineOdd n)
    exact Eq.mp (congrArg (OddPair (line w)) (hlineη w)) h
  let Comparison (ξ ξ' : A →ₗ[ℝ] ℂ) : Prop :=
    JointCompactTypeSubquotientsEquivalent
      (g := L) (W₁ := (P ξ).toSubmodule) (W₂ := (P ξ').toSubmodule)
      μ (ρ ξ) (d ξ) (ρ ξ') (d ξ')
  have hComp : Comparison (line z) (line (-z)) :=
    exists_equiv_normalizedPrincipalSeries_compactType_subquotients_of_odd_intertwiners
      Bhat Khat m logA hm hlog δ μ hμ hlogM hres b k hBK hb hk roots ν₀ slope hOdd z
  exact Eq.mp (congrArg₂ Comparison hν hη) hComp

end Covering

end Langlands.RealCoveringGroups
